/* SPDX-License-Identifier: GPL-2.0-or-later */
/* Section matching, layout and memory allocation */
#include "gsplnk.h"
#include <stdlib.h>
#include <ctype.h>

OSecVec g_outsecs;        /* leaf output sections in output-file order */
OSec *g_text, *g_data, *g_bss;
MemVec g_memlist;      /* configured memory sorted by (page, origin) */

typedef struct Piece { ISec *sec; Assign *as; } Piece;
typedef struct Plan { VEC(Piece) pieces; } Plan;

OSec *find_osec_by_name(const char *name)
{
    for (size_t i = 0; i < g_outsecs.n; i++)
        if (!strncmp(g_outsecs.v[i]->name, name, 8)) return g_outsecs.v[i];
    return NULL;
}

u64 isec_runaddr(const ISec *s)  { return s->os ? s->os->vaddr + s->off : 0; }
u64 isec_loadaddr(const ISec *s) { return s->os ? s->os->paddr + s->off : 0; }

/* ------------------------------------------------------------- free lists */
static void mem_init_free(Memory *m)
{
    m->free_lo.n = m->free_hi.n = 0;
    VPUSH(m->free_lo, m->org);
    VPUSH(m->free_hi, m->org + m->len);
}

static int mem_take(Memory *m, u64 a, u64 b)
{
    for (size_t i = 0; i < m->free_lo.n; i++) {
        u64 lo = m->free_lo.v[i], hi = m->free_hi.v[i];
        if (a < lo || b > hi) continue;
        if (a == lo && b == hi) {
            for (size_t k = i; k + 1 < m->free_lo.n; k++) { m->free_lo.v[k] = m->free_lo.v[k + 1]; m->free_hi.v[k] = m->free_hi.v[k + 1]; }
            m->free_lo.n--; m->free_hi.n--;
        } else if (a == lo) m->free_lo.v[i] = b;
        else if (b == hi) m->free_hi.v[i] = a;
        else {
            VPUSH(m->free_lo, 0); VPUSH(m->free_hi, 0);
            for (size_t k = m->free_lo.n - 1; k > i + 1; k--) { m->free_lo.v[k] = m->free_lo.v[k - 1]; m->free_hi.v[k] = m->free_hi.v[k - 1]; }
            m->free_lo.v[i + 1] = b; m->free_hi.v[i + 1] = hi;
            m->free_hi.v[i] = a;
        }
        return 1;
    }
    return 0;
}

static u64 round_up(u64 v, u64 a) { return a > 1 ? (v + a - 1) / a * a : v; }

/* align: absolute; oalign: counted from the memory's origin (inputs' alignment) */
static int mem_find(Memory *m, u64 size, u64 align, u64 oalign, u64 block, u64 *out)
{
    for (size_t i = 0; i < m->free_lo.n; i++) {
        u64 lo = m->free_lo.v[i], hi = m->free_hi.v[i];
        u64 a = round_up(lo, align);
        if (oalign > 1 && a >= m->org) a = m->org + round_up(a - m->org, oalign);
        if (block) {
            if (size <= block) { if (a / block != (a + (size ? size - 1 : 0)) / block) a = round_up(a, block); }
            else a = round_up(a, block);
        }
        if (a < lo || a + size > hi || a + size < a) continue;
        *out = a; return 1;
    }
    return 0;
}

static Memory *find_mem(const char *name, int page)
{
    for (size_t i = 0; i < g_memlist.n; i++) {
        Memory *m = g_memlist.v[i];
        if (!strncmp(m->name, name, 8) && (page < 0 || m->page == page)) return m;
    }
    return NULL;
}

static Memory *mem_containing(u64 addr, u64 len, int page)
{
    for (size_t i = 0; i < g_memlist.n; i++) {
        Memory *m = g_memlist.v[i];
        if ((page < 0 || m->page == page) && addr >= m->org && addr + len <= m->org + m->len) return m;
    }
    return NULL;
}

static int cmp_mem(const void *a, const void *b)
{
    const Memory *x = *(Memory *const *)a, *y = *(Memory *const *)b;
    if (x->page != y->page) return x->page < y->page ? -1 : 1;
    if (x->org != y->org) return x->org < y->org ? -1 : 1;
    return 0;
}

static void setup_memory(void)
{
    if (g_mems.n == 0) {
        Memory *m = xcalloc(1, sizeof *m);
        strcpy(m->name, "*dfltmem"); m->org = 0; m->len = 0x100000000ull; m->attr = 15;
        VPUSH(g_mems, m);
    }
    for (size_t i = 0; i < g_mems.n; i++) { VPUSH(g_memlist, g_mems.v[i]); mem_init_free(g_mems.v[i]); }
    qsort(g_memlist.v, g_memlist.n, sizeof(Memory *), cmp_mem);
    for (size_t i = 0; i + 1 < g_memlist.n; i++) {
        Memory *a = g_memlist.v[i], *b = g_memlist.v[i + 1];
        if (a->page == b->page && a->org + a->len > b->org && a->org + a->len <= 0x100000000ull)
            lnk_error("memory types %.8s and %.8s on page %d overlap", a->name, b->name, a->page);
    }
}

/* ----------------------------------------------------------- input matching */
static const char *base_of(const char *p)
{
    const char *b = p;
    for (const char *q = p; *q; q++) if (*q == '/' || *q == '\\' || *q == ':') b = q + 1;
    return b;
}

static int obj_matches(const Obj *o, const char *file)
{
    if (!file) return 1;
    if (!ci_cmp(o->path, file) || !ci_cmp(o->disp, file)) return 1;
    if (!ci_cmp(base_of(o->path), base_of(file))) return 1;
    if (o->member && !ci_cmp(o->member, file)) return 1;
    return 0;
}

static int name_in(char **names, size_t n, const char *s)
{
    for (size_t i = 0; i < n; i++) if (!strncmp(names[i], s, 8)) return 1;
    return 0;
}

static void add_input(OSec *os, Plan *pl, ISec *s)
{
    s->assigned = 1; s->os = os;
    VPUSH(os->inputs, s);
    Piece p = { s, NULL }; VPUSH(pl->pieces, p);
}

static void match_inputs(OSec *os)
{
    Plan *pl = os->plan;
    if (!os->has_braces || os->items.n == 0) {
        for (size_t i = 0; i < g_objs.n; i++) {
            Obj *o = g_objs.v[i];
            for (int k = 0; k < o->nscns; k++) {
                ISec *s = &o->secs[k];
                if (!s->assigned && !strncmp(s->name, os->name, 8)) add_input(os, pl, s);
            }
        }
        return;
    }
    for (size_t it = 0; it < os->items.n; it++) {
        InItem *ii = &os->items.v[it];
        if (ii->is_assign) { Piece p = { NULL, &ii->as }; VPUSH(pl->pieces, p); continue; }
        if (ii->exclude) continue;
        if (!ii->explicit_sects && !ii->file) continue;
        for (size_t i = 0; i < g_objs.n; i++) {
            Obj *o = g_objs.v[i];
            if (!obj_matches(o, ii->file)) continue;
            for (int k = 0; k < o->nscns; k++) {
                ISec *s = &o->secs[k];
                if (s->assigned) continue;
                if (ii->explicit_sects && !name_in(ii->names.v, ii->names.n, s->name)) continue;
                add_input(os, pl, s);
            }
        }
    }
}

/* ------------------------------------------------------------------ layout */
static u64 isec_align(const ISec *s)
{
    int f = (int)((s->flags & STYP_ALIGN_MASK) >> STYP_ALIGN_SHIFT);
    /* GSPLNK 6.10, measured under DOSBox: field n aligns to 2^n bits, except
       field 1 (`.bss sym,size,2`), which aligns to 0x200 bits like field 9 */
    if (f == 1) return 0x200;
    return f ? (u64)1 << f : 1;
}

static void layout_osec(OSec *os)
{
    Plan *pl = os->plan;
    u64 dot = 0, maxalign = 1;
    u32 tflags = 0; int any = 0, anyin = 0;
    for (size_t i = 0; i < pl->pieces.n; i++) {
        Piece *p = &pl->pieces.v[i];
        if (p->as) {
            if (p->as->name) continue;                          /* symbol assignment: later */
            int err = 0;
            i64 v = expr_eval_ctx(p->as->e, &dot, 0, &err);
            if (err) continue;
            u64 nd = dot;
            switch (p->as->op) {
            case '=': nd = (u64)v; break;
            case '+': nd = dot + (u64)v; break;
            case '-': nd = dot - (u64)v; break;
            case '*': nd = dot * (u64)v; break;
            case '/': nd = v ? dot / (u64)v : dot; break;
            }
            if (nd < dot) { lnk_error("attempt to decrement DOT"); continue; }
            dot = nd;
            continue;
        }
        ISec *s = p->sec;
        tflags |= s->flags; anyin = 1;
        if (s->size == 0) { s->off = dot; continue; }
        u64 al = isec_align(s);
        if (al > maxalign) maxalign = al;
        dot = round_up(dot, al);
        s->off = dot;
        dot += s->size;
        any = 1;
    }
    os->size = dot;
    u32 tb = tflags & 0xff;
    int af = 0; while (((u64)1 << af) < maxalign) af++;
    os->flags = anyin ? (tb | (u32)(af << STYP_ALIGN_SHIFT)) : 0;
    os->ualign = maxalign;
    os->initialized = any && !(tb & STYP_BSS) && (tb & (STYP_TEXT | STYP_DATA | STYP_COPY));
    if (os->type == ST_DSECT) os->flags |= STYP_DSECT;
    else if (os->type == ST_NOLOAD) os->flags |= STYP_NOLOAD;
    else if (os->type == ST_COPY) os->flags |= STYP_COPY;
}

/* ----------------------------------------------------------- the allocator */
/* Find a place for `size` bits under allocation spec `al` (may be NULL). */
static int place(OSec *u, u64 size, u64 ualign, const Alloc *al, u64 *addr_out, Memory **mem_out)
{
    u64 oalign = ualign > 1 ? ualign : 1;         /* the inputs': counted from the memory origin */
    u64 align = 1;                                 /* align() in the command file: absolute */
    if (u->align > align) align = u->align;
    if (al && al->align > align) align = al->align;
    u64 block = u->block; if (al && al->block > block) block = al->block;
    int page = u->page >= 0 ? u->page : (al && al->page >= 0 ? al->page : 0);
    if (al && al->kind == ALLOC_ADDR) {
        u64 a = al->addr;
        Memory *m = mem_containing(a, size ? size : 1, page);
        if (!m) { lnk_error("binding address %02llx for %.8s is outside all memory on page %d", (unsigned long long)a, u->name, page); return 0; }
        if ((align > 1 && a % align) || (oalign > 1 && a % oalign)) { lnk_error("binding address %02llx incompatible with alignment for %.8s", (unsigned long long)a, u->name); return 0; }
        if (size && !mem_take(m, a, a + size)) { lnk_error("binding address %02llx for %.8s overlays another section", (unsigned long long)a, u->name); return 0; }
        *addr_out = a; *mem_out = m; return 1;
    }
    if (al && al->kind == ALLOC_MEM) {
        Memory *m = find_mem(al->mem, page);
        if (!m) { lnk_error("cannot allocate %.8s in %.8s (page %d)", u->name, al->mem, page); return 0; }
        u64 a;
        if (size == 0 && !u->is_group) { *addr_out = m->org; *mem_out = m; return 1; }   /* the original parks an empty section at the memory origin */
        if (!mem_find(m, size, align, oalign, block, &a)) {
            lnk_error("%.8s won't fit into configured memory at %02llx (page %d)", u->name, (unsigned long long)m->org, m->page);
            return 0;
        }
        if (size) mem_take(m, a, a + size);
        *addr_out = a; *mem_out = m; return 1;
    }
    for (size_t i = 0; i < g_memlist.n; i++) {
        Memory *m = g_memlist.v[i];
        if (m->page != page) continue;
        u64 a;
        if (mem_find(m, size, align, oalign, block, &a)) {
            if (size) mem_take(m, a, a + size);
            *addr_out = a; *mem_out = m; return 1;
        }
    }
    lnk_error("can't allocate %.8s, size %08llx (page %d)", u->name, (unsigned long long)size, page);
    return 0;
}

static int unit_is_bound(OSec *u)
{
    return u->bound_addr_valid || (u->have_load && u->load.kind == ALLOC_ADDR) || (u->have_run && u->run.kind == ALLOC_ADDR);
}

static void set_leaf_addrs(OSec *k, u64 pbase, u64 vbase)
{
    k->paddr = pbase + k->off_in_group;
    k->vaddr = vbase + k->off_in_group;
    k->allocated = 1;
}

/* 1 if any input object was assembled for the TMS34020 (F_GSP34020, header flags 0x120) */
static int any_obj_34020(void)
{
    static int known = -1;
    if (known < 0) {
        known = 0;
        for (size_t i = 0; i < g_objs.n; i++) if ((g_objs.v[i]->flags & 0x0f0) == 0x020) { known = 1; break; }
    }
    return known;
}

static void allocate_unit(OSec *u)
{
    Alloc tmp; memset(&tmp, 0, sizeof tmp); tmp.page = -1;
    const Alloc *ld = u->have_load ? &u->load : NULL;
    const Alloc *rn = u->have_run ? &u->run : NULL;
    if (!ld && !rn && u->bound_addr_valid) { tmp.kind = ALLOC_ADDR; tmp.addr = u->bound_addr; ld = &tmp; }

    u64 size = 0, ualign = 1;
    if (!u->is_group) { size = u->size; ualign = u->ualign; }
    else {
        for (size_t i = 0; i < u->kids.n; i++) {
            OSec *k = u->kids.v[i];
            if (k->have_load || k->have_run) lnk_warn("no allocation allowed within GROUP - allocation for %.8s ignored", k->name);
            if (k->ualign > 1) lnk_warn("can't align within %s - section %.8s not aligned", u->is_union ? "UNION" : "GROUP", k->name);
            if (u->is_union) { k->off_in_group = 0; if (k->size > size) size = k->size; }
            else { k->off_in_group = size; size += k->size; }
        }
    }
    u->size = size;

    if (!u->is_group && ((u->type == ST_DSECT) || (u->is_default && size == 0))) {
        u->paddr = u->vaddr = 0; u->allocated = 1; return;
    }
    u64 pa = 0, va = 0; Memory *m = NULL, *m2 = NULL;
    const Alloc *first = ld ? ld : rn;
    /* Input .align and the section start.  TMS34010 links: GSPLNK 6.10 aligns an
       output section's start to its inputs' alignment COUNTED FROM THE MEMORY'S
       ORIGIN (place() -> mem_find's oalign).  Mortal Kombat 2's .text follows SHADORG
       (ends ff802720) and starts at ff802800 because DIAGDTST.OBJ's .text is aligned
       to 0x200 bits (flags 0x920); a section at an unaligned origin stays there
       (measured under DOSBox: org 01045010, .bss input aligned 32..1024).
       TMS34020 links (Revolution X, commit 29c7f1d) keep the rule measured there:
       the start is aligned only by align() in the command file. */
    if (any_obj_34020()) ualign = 1;
    if (!place(u, size, ualign, first, &pa, &m)) {
        if (u->is_group) { for (size_t i = 0; i < u->kids.n; i++) lnk_error("section %.8s not built", u->kids.v[i]->name); }
        else lnk_error("section %.8s not built", u->name);
        return;
    }
    va = pa;
    if (ld && rn) { if (!place(u, size, ualign, rn, &va, &m2)) va = pa; }
    else if (!ld && rn) { pa = va; }
    if (!u->is_group) {
        u->paddr = pa; u->vaddr = va; u->allocated = 1; u->mempage = m->page;
        if (!u->has_fill && m->has_fill) { u->has_fill = 1; u->fill = m->fill; }
    } else {
        for (size_t i = 0; i < u->kids.n; i++) {
            OSec *k = u->kids.v[i];
            set_leaf_addrs(k, pa, va); k->mempage = m->page;
            if (!k->has_fill) { if (u->has_fill) { k->has_fill = 1; k->fill = u->fill; } else if (m->has_fill) { k->has_fill = 1; k->fill = m->fill; } }
        }
    }
}

/* ---------------------------------------------------------------- driver */
static OSec *new_default_osec(const char *name)
{
    OSec *os = xcalloc(1, sizeof *os);
    strncpy(os->name, name, 8);
    os->page = -1; os->load.page = os->run.page = -1;
    os->is_default = 1;
    os->plan = xcalloc(1, sizeof(Plan));
    return os;
}

static void init_plans(OSec *u)
{
    if (u->is_group) { for (size_t i = 0; i < u->kids.n; i++) { u->kids.v[i]->plan = xcalloc(1, sizeof(Plan)); u->kids.v[i]->group = u; } }
    else u->plan = xcalloc(1, sizeof(Plan));
}

void do_allocation(void)
{
    setup_memory();

    VEC(OSec *) units = {0};
    for (size_t i = 0; i < g_sections.n; i++) { init_plans(g_sections.v[i]); VPUSH(units, g_sections.v[i]); }

    /* explicit specs in order */
    for (size_t i = 0; i < units.n; i++) {
        OSec *u = units.v[i];
        if (u->is_group) for (size_t k = 0; k < u->kids.n; k++) match_inputs(u->kids.v[k]);
        else match_inputs(u);
    }
    /* default output sections for the rest: .text .data .bss first, then others in order of appearance */
    static const char *dflt[] = { ".text", ".data", ".bss" };
    for (int d = 0; d < 3; d++) {
        OSec *os = NULL;
        for (size_t i = 0; i < g_objs.n; i++)
            for (int k = 0; k < g_objs.v[i]->nscns; k++) {
                ISec *s = &g_objs.v[i]->secs[k];
                if (s->assigned || strncmp(s->name, dflt[d], 8)) continue;
                if (!os) { os = new_default_osec(dflt[d]); VPUSH(units, os); }
                add_input(os, os->plan, s);
            }
    }
    for (size_t i = 0; i < g_objs.n; i++)
        for (int k = 0; k < g_objs.v[i]->nscns; k++) {
            ISec *s = &g_objs.v[i]->secs[k];
            if (s->assigned) continue;
            OSec *os = new_default_osec(s->name); VPUSH(units, os);
            for (size_t j = i; j < g_objs.n; j++)
                for (int kk = 0; kk < g_objs.v[j]->nscns; kk++) {
                    ISec *t = &g_objs.v[j]->secs[kk];
                    if (!t->assigned && !strncmp(t->name, s->name, 8)) add_input(os, os->plan, t);
                }
        }

    /* layout every leaf */
    for (size_t i = 0; i < units.n; i++) {
        OSec *u = units.v[i];
        if (u->is_group) for (size_t k = 0; k < u->kids.n; k++) layout_osec(u->kids.v[k]);
        else layout_osec(u);
    }
    /* allocate: bound units first, then the rest in order */
    for (int pass = 0; pass < 2; pass++)
        for (size_t i = 0; i < units.n; i++) {
            OSec *u = units.v[i];
            if ((pass == 0) != unit_is_bound(u)) continue;
            allocate_unit(u);
        }
    /* output order */
    for (size_t i = 0; i < units.n; i++) {
        OSec *u = units.v[i];
        if (u->is_group) for (size_t k = 0; k < u->kids.n; k++) VPUSH(g_outsecs, u->kids.v[k]);
        else VPUSH(g_outsecs, u);
    }
    for (size_t i = 0; i < g_outsecs.n; i++) {
        OSec *o = g_outsecs.v[i];
        o->scnum = (int)i + 1;
        if (!strcmp(o->name, ".text") && !g_text) g_text = o;
        else if (!strcmp(o->name, ".data") && !g_data) g_data = o;
        else if (!strcmp(o->name, ".bss") && !g_bss) g_bss = o;
    }
}

/* Enumerate the pieces (input sections) of an output section in layout order. */
int osec_pieces(const OSec *os, void (*cb)(void *, ISec *, u64, u64), void *arg)
{
    const Plan *pl = os->plan;
    int n = 0;
    for (size_t i = 0; i < pl->pieces.n; i++)
        if (pl->pieces.v[i].sec) { cb(arg, pl->pieces.v[i].sec, pl->pieces.v[i].sec->off, pl->pieces.v[i].sec->size); n++; }
    return n;
}
