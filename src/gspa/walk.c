/* gspa: assembly walk (layout + emit) and directives.  GPL-2.0-or-later */
#include "gspa.h"

int g_szchg, g_szimm; extern u64 g_pc; extern int g_pc_sect; extern int g_walk_emit, g_changed;
static int walk_id; int g_cur_idx = -1;
char **g_files; int g_nfiles; long long g_end_pad = -1;
int g_cur_idx_get(void) { return g_cur_idx; }
int g_walk_id_get(void) { return walk_id; }

static void sec_init(int i, const char *name, int bss, u32 flags) {
    memset(&sects[i], 0, sizeof sects[i]);
    strncpy(sects[i].name, name, 15); sects[i].is_bss = bss; sects[i].flags = flags; sects[i].used = 1;
}
static void sections_init(void) {
    if (nsects) return;
    sec_init(0, ".text", 0, 0x420); sec_init(1, ".data", 0, 0x40); sec_init(2, ".bss", 1, 0x80); nsects = 3;
}
static int sect_find(const char *name, int create, int bss, u32 flags) {
    for (int i = 0; i < nsects; i++) if (!strcmp(sects[i].name, name)) return i;
    if (!create || nsects >= MAXSECT_) return -1;
    sec_init(nsects, name, bss, flags); return nsects++;
}

void sec_put(int s, u64 bitpos, u64 value, int nbits) {
    Section *sc = &sects[s];
    size_t need = (size_t)((bitpos + nbits + 7) / 8);
    if (need > sc->cap) { size_t nc = need * 2 + 64; sc->data = xrealloc(sc->data, nc); memset(sc->data + sc->cap, 0, nc - sc->cap); sc->cap = nc; }
    for (int i = 0; i < nbits; i++) {
        u64 b = bitpos + i; u8 m = (u8)(1u << (b & 7));
        if ((value >> i) & 1) sc->data[b >> 3] |= m; else sc->data[b >> 3] &= (u8)~m;
    }
}

void emit_bits(u64 value, int nbits) {
    Section *sc = &sects[cur_sect];
    if (g_walk_emit && !sc->is_bss) {
        if (nbits == 16 && (sc->bits & 7) == 0) {
            size_t p = (size_t)(sc->bits >> 3), need = p + 2;
            if (need > sc->cap) { size_t nc = need * 2 + 64; sc->data = xrealloc(sc->data, nc); memset(sc->data + sc->cap, 0, nc - sc->cap); sc->cap = nc; }
            sc->data[p] = (u8)value; sc->data[p + 1] = (u8)(value >> 8);
        } else sec_put(cur_sect, sc->bits, value, nbits);
    }
    sc->bits += nbits;
}

static void add_reloc(u32 vaddr, int tsect, Sym *tsym, u16 type) {
    Section *sc = &sects[cur_sect];
    if (sc->nrel == sc->caprel) { sc->caprel = sc->caprel ? sc->caprel * 2 : 64; sc->rel = xrealloc(sc->rel, sc->caprel * sizeof *sc->rel); }
    Reloc *r = &sc->rel[sc->nrel++]; r->vaddr = vaddr; r->tsect = tsect; r->tsym = tsym; r->type = type; r->symndx = 0; r->lab = NULL;
}

void emit_value(Val *v, int nbits) {
    if (v->k == V_ABS) {
        if (nbits == 16 && (v->v < -32768 || v->v > 65535) && g_walk_emit) warn("WARNING - VALUE TRUNCATED");
        emit_bits((u64)v->v, nbits); return;
    }
    if (nbits != 32 && nbits != 16) { if (g_walk_emit) err("RELOCATABLE FIELD MUST BE 32 BITS"); emit_bits(0, nbits); return; }
    u32 at = (u32)sects[cur_sect].bits;
    if (g_walk_emit) {
        if (v->k == V_REL) { add_reloc(at, v->sect, NULL, nbits == 32 ? 021 : 020); sects[cur_sect].rel[sects[cur_sect].nrel - 1].lab = v->sym; }
        else add_reloc(at, -1, v->sym, nbits == 32 ? 021 : 020);
    }
    emit_bits((u64)v->v, nbits);
}

void emit_value_neg(Val *v) {
    u32 at = (u32)sects[cur_sect].bits;
    if (g_walk_emit) { if (v->k == V_REL) add_reloc(at, v->sect, NULL, 030); else add_reloc(at, -1, v->sym, 030); }
    emit_bits((u64)(u32)~v->v, 32);
}

/* ------------------------------------------------------------------ */
static void define_label(Stmt *st, const char *name) {
    Sym *s = sym_decl(name);
    if (g_walk_emit && s->stamp == walk_id && s->is_def) { err("DUPLICATE DEFINITION"); return; }
    if (s->kind == SY_EQU && s->is_def && s->stamp == walk_id) { if (g_walk_emit) err("DUPLICATE DEFINITION"); return; }
    i64 val = (i64)sects[cur_sect].bits;
    if (s->is_def && s->kind == SY_LABEL && (s->val != val || s->sect != cur_sect)) g_changed = 1;
    s->pval = s->is_def ? s->val : val;
    s->kind = SY_LABEL; s->sect = cur_sect; s->val = val; s->is_def = 1; s->stamp = walk_id; s->rel = 1;
    (void)st;
}

void equ_now(const char *label, const char *args) {
    Val v; const char *end; Sym *s = sym_decl(label);
    int sv = g_quiet_err; g_quiet_err = 1; expr_undef_seen = 0;
    int ok = expr_eval(args, &end, &v, 0);
    g_quiet_err = sv;
    if (!ok || expr_undef_seen) return;
    if (v.k == V_EXT) { s->kind = SY_EQU; s->is_def = 1; s->val = v.v; s->alias = v.sym; s->rel = 0; return; }
    s->alias = NULL;
    if (!s->is_def) s->defidx = nstmts;
    s->kind = SY_EQU; s->is_def = 1; s->val = v.v; s->rel = v.k == V_REL; s->sect = v.k == V_REL ? v.sect : -1;
}

static void do_equ(Stmt *st) {
    if (!st->label) { if (g_walk_emit) err("LABEL REQUIRED"); return; }
    Val v; const char *end;
    expr_undef_seen = 0;
    Sym *s = sym_decl(st->label);
    if (!expr_eval(st->args, &end, &v, 0)) return;
    if (expr_undef_seen && !g_walk_emit && s->is_def) return;   /* keep previous value */
    if (v.k == V_EXT) { if (s->is_ref) { if (g_walk_emit) err("CANNOT EQUATE AN EXTERNAL TO AN EXTERNAL"); return; } s->kind = SY_EQU; s->is_def = 1; s->stamp = walk_id; s->val = v.v; s->alias = v.sym; s->rel = 0; return; }
    s->alias = NULL;
    if (s->is_def && s->kind == SY_EQU && (s->val != v.v)) { /* redefinable (.set) */ }
    if (s->defidx > g_cur_idx && s->defidx == (1 << 30)) s->defidx = g_cur_idx;
    s->kind = SY_EQU; s->is_def = 1; s->stamp = walk_id;
    s->val = v.v; s->rel = v.k == V_REL; s->sect = v.k == V_REL ? v.sect : -1;
}

static void data_list(const char *args, int nbits) {
    char *av[256]; int n = split_args(args, av, 256); if (n > 256) n = 256;
    for (int i = 0; i < n; i++) {
        Val v; const char *end;
        if (!av[i][0]) { if (g_walk_emit) err("OPERAND MISSING"); emit_bits(0, nbits); free(av[i]); continue; }
        if ((av[i][0] == '"' || av[i][0] == '\'') && strlen(av[i]) > 3) {
            size_t l = strlen(av[i]); char q = av[i][0];
            int single = 1; for (size_t k = 1; k + 1 < l; k++) { if (av[i][k] == q) { if (av[i][k + 1] == q) k++; else { single = 0; break; } } }
            if (single && av[i][l - 1] == q) { for (size_t k = 1; k + 1 < l; k++) { if (av[i][k] == q && av[i][k + 1] == q) k++; emit_bits((u8)av[i][k], nbits); } free(av[i]); continue; }
        }
        if (expr_eval(av[i], &end, &v, 0)) {
            if (*end && g_walk_emit) err("EXPRESSION NOT TERMINATED PROPERLY");
            emit_value(&v, nbits);
        } else emit_bits(0, nbits);
        free(av[i]);
    }
}

static void do_string(const char *args) {
    const char *p = args;
    while (*p) {
        while (*p == ' ' || *p == '\t') p++;
        if (!*p) break;
        if (*p == '"' || *p == '\'') {
            char q = *p++;
            for (;;) {
                if (!*p) { if (g_walk_emit) err("CLOSE QUOTE MISSING"); break; }
                if (*p == q) { if (p[1] == q) { emit_bits((u8)q, 8); p += 2; continue; } p++; break; }
                emit_bits((u8)*p, 8); p++;
            }
        } else {
            const char *s = p; int depth = 0;
            while (*p && (depth || *p != ',')) { if (*p == '(') depth++; if (*p == ')') depth--; p++; }
            char *t = xstrndup(s, p - s); Val v; const char *end;
            if (expr_eval(t, &end, &v, 0)) emit_value(&v, 8); else emit_bits(0, 8);
            free(t);
        }
        if (*p == ',') p++;
    }
}

static void pad_to(u64 mult, int setflag) {
    Section *sc = &sects[cur_sect];
    if (setflag) { int lg = 0; u64 m = mult; while (m > 1 && !(m & 1)) { m >>= 1; lg++; } if (m == 1 && lg > (int)((sc->flags >> 8) & 15)) sc->flags = (sc->flags & ~0xf00u) | (unsigned)lg << 8; }
    u64 r = sc->bits % mult;
    if (r) {
        u64 pad = mult - r;
        if (setflag && !sc->is_bss && !(pad & 15) && !(sc->bits & 15)) {
            /* .align, in any initialised section as GSPA does: a jump over the padding, then NOPs */
            u64 n = pad / 16;
            if (n >= 2 && n - 1 <= 127) emit_bits(0xc000u | (unsigned)(n - 1), 16); else emit_bits(0x0300, 16);
            for (u64 i = 1; i < n; i++) emit_bits(0x0300, 16);
        } else sc->bits += pad;
    }
}

static void do_ref_def(Stmt *st, int kind) {   /* 0 def, 1 ref, 2 globl */
    char *av[256]; int n = split_args(st->args, av, 256); if (n > 256) n = 256;
    for (int i = 0; i < n; i++) {
        if (av[i][0]) {
            Sym *s = sym_decl(av[i]);
            if (kind == 1) s->is_ref = 1; else s->is_glob = 1;
        }
        free(av[i]);
    }
}

static void directive(Stmt *st) {
    const char *op = st->op;
    char d[16]; size_t n = strlen(op); if (n >= sizeof d) { if (g_walk_emit) err("INVALID OPCODE"); return; }
    for (size_t i = 0; i <= n; i++) d[i] = (char)tolower((unsigned char)op[i]);
    if (st->label && strcmp(d, ".set") && strcmp(d, ".equ") && strcmp(d, ".bss") && strcmp(d, ".usect") && strcmp(d, ".sym") ) {}
    if (!strcmp(d, ".text")) { cur_sect = 0; return; }
    if (!strcmp(d, ".data")) { cur_sect = 1; return; }
    if (!strcmp(d, ".bss") || !strcmp(d, ".usect")) {
        int is_us = d[1] == 'u';
        char *av[8]; int na = split_args(st->args, av, 8); if (na > 8) na = 8;
        char *nm; int si = 2; int sz_i = 1;
        if (is_us) {
            if (na < 2) { if (g_walk_emit) err("OPERAND MISSING"); goto bdone; }
            int l = (int)strlen(av[0]); if (l >= 2 && (av[0][0] == '"' || av[0][0] == '\'')) { av[0][l - 1] = 0; memmove(av[0], av[0] + 1, l - 1); }
            si = sect_find(av[0], 1, 1, 0x80);
            nm = st->label; sz_i = 1;
        } else {
            if (na < 2) { if (g_walk_emit) err("OPERAND MISSING"); goto bdone; }
            nm = av[0]; sz_i = 1; si = 2;
        }
        i64 size; Val v; const char *end;
        if (!expr_eval(av[sz_i], &end, &v, 0) || v.k != V_ABS) { if (g_walk_emit) err("ABSOLUTE VALUE REQUIRED"); goto bdone; }
        size = v.v;
        if (na > 2 && !is_us) {          /* .bss name,size,alignment(bits) */
            Val av3; i64 al = 0;
            if (expr_eval(av[2], &end, &av3, 0) && av3.k == V_ABS) al = av3.v;
            if (al > 1 && (al & (al - 1)) == 0) {
                int lg = 0; for (i64 m = al; m > 1; m >>= 1) lg++;
                if (lg > (int)((sects[si].flags >> 8) & 15)) sects[si].flags = (sects[si].flags & ~0xf00u) | (unsigned)lg << 8;
                sects[si].bits = (sects[si].bits + (u64)al - 1) & ~((u64)al - 1);
            }
        }
        if (nm && *nm) {
            Sym *s = sym_decl(nm);
            if (g_walk_emit && s->stamp == walk_id && s->is_def) err("DUPLICATE DEFINITION");
            else {
                i64 val = (i64)sects[si].bits;
                if (s->is_def && s->kind == SY_LABEL && (s->val != val || s->sect != si)) g_changed = 1;
                            s->pval = s->is_def ? s->val : val;
                s->kind = SY_LABEL; s->sect = si; s->val = val; s->is_def = 1; s->stamp = walk_id; s->rel = 1;
            }
        }
        sects[si].bits += (u64)size;
    bdone:
        for (int i = 0; i < na; i++) free(av[i]);
        return;
    }
    if (!strcmp(d, ".sect")) {
        char *nm = xstrdup(st->args); int l = (int)strlen(nm);
        if (l >= 2 && (nm[0] == '"' || nm[0] == '\'')) { nm[l - 1] = 0; memmove(nm, nm + 1, l - 1); }
        int si = sect_find(nm, 1, 0, 0x40); free(nm);
        if (si >= 0) cur_sect = si;
        return;
    }
    if (!strcmp(d, ".word")) { data_list(st->args, 16); return; }
    if (!strcmp(d, ".long") || !strcmp(d, ".int")) { data_list(st->args, 32); return; }
    if (!strcmp(d, ".byte")) { data_list(st->args, 8); return; }
    if (!strcmp(d, ".string")) { do_string(st->args); return; }
    if (!strcmp(d, ".field")) {
        char *av[4]; int na = split_args(st->args, av, 4);
        Val v; const char *end; i64 sz = 16;
        if (na >= 2) { Val z; if (expr_eval(av[1], &end, &z, 0) && z.k == V_ABS) sz = z.v; }
        if (sz < 1 || sz > 32) { if (g_walk_emit) err("BAD FIELD WIDTH"); sz = 16; }
        if (na >= 1 && expr_eval(av[0], &end, &v, 0)) {
            if (v.k != V_ABS && sz == 32) emit_value(&v, 32); else emit_bits((u64)v.v & (sz == 32 ? 0xffffffffull : ((1ull << sz) - 1)), (int)sz);
        } else emit_bits(0, (int)sz);
        for (int i = 0; i < na && i < 4; i++) free(av[i]);
        return;
    }
    if (!strcmp(d, ".space") || !strcmp(d, ".bes")) {
        Val v; const char *end;
        if (expr_eval(st->args, &end, &v, 0) && v.k == V_ABS && v.v >= 0) {
            if (d[1] == 'b' ) { /* label at end */ }
            sects[cur_sect].bits += (u64)v.v;
        }
        return;
    }
    if (!strcmp(d, ".even")) { pad_to(16, 0); return; }
    if (!strcmp(d, ".align")) {
        i64 a = g_v20 ? 1024 : 512;      /* the instruction cache segment of the 34020 is twice as long */
        if (st->args && *st->args) { Val v; const char *end; if (expr_eval(st->args, &end, &v, 0) && v.k == V_ABS && v.v > 0) a = v.v; }
        pad_to((u64)a, 1); return;
    }
    if (!strcmp(d, ".label")) { char *nm = xstrdup(st->args ? st->args : ""); nm[strcspn(nm, " \t;")] = 0; if (*nm) { define_label(st, nm); sym_decl(nm)->dotlabel = 1; } else if (g_walk_emit) err("LABEL REQUIRED"); free(nm); return; }
    if (!strcmp(d, ".def")) { do_ref_def(st, 0); return; }
    if (!strcmp(d, ".ref")) { do_ref_def(st, 1); return; }
    if (!strcmp(d, ".globl") || !strcmp(d, ".global")) { do_ref_def(st, 2); return; }
    if (!strcmp(d, ".set") || !strcmp(d, ".equ")) { do_equ(st); return; }
    if (!strcmp(d, ".file")) {
        char *nm = xstrdup(st->args); int l = (int)strlen(nm);
        if (l >= 2 && (nm[0] == '"' || nm[0] == '\'')) { nm[l - 1] = 0; memmove(nm, nm + 1, l - 1); }
        if (g_walk_emit) { g_files = xrealloc(g_files, (g_nfiles + 1) * sizeof *g_files); g_files[g_nfiles++] = xstrdup(nm); }
        free(g_filename); g_filename = nm; return;
    }
    if (!strcmp(d, ".include")) { if (g_walk_emit) err("COPY FILE OPEN ERROR"); return; }
    if (!strcmp(d, ".mlib")) { if (g_walk_emit) err("CANNOT OPEN LIBRARY"); return; }
    if (!strcmp(d, ".if")) { if (g_walk_emit) { Val v; const char *en; expr_eval(st->args ? st->args : "", &en, &v, 0); } return; }
    /* listing/format/debug directives: ignored */
    static const char *ign[] = { ".option", ".width", ".title", ".mnolist", ".mlist", ".list", ".nolist", ".page", ".length", ".tab",
        ".sslist", ".ssnolist", ".fclist", ".fcnolist", ".version", ".sym", ".stag", ".etag", ".utag", ".member", ".eos", ".func", ".endfunc",
        ".block", ".endblock", ".line", ".eject", ".newblock", ".sblock", ".asect", ".struct", ".endstruct", ".tag", NULL };
    for (int i = 0; ign[i]; i++) if (!strcmp(d, ign[i])) return;
    if (g_walk_emit) err("INVALID OPCODE");
}

void walk(int emit) {
    sections_init();
    walk_id++;
    g_walk_emit = emit; g_quiet_err = !emit; g_changed = 0;
    for (int i = 0; i < nsects; i++) {
        Section *sc = &sects[i];
        if (emit) {
            size_t need = (size_t)((sc->bits + 7) / 8);
            free(sc->data); sc->data = xcalloc(need + 8, 1); sc->cap = need + 8;
        }
        sc->bits = 0; sc->nrel = 0;
    }
    cur_sect = 0;
    for (int i = 0; i < nstmts; i++) {
        Stmt *st = &stmts[i];
        cur_stmt = st; g_cur_idx = i;
        g_pc = sects[cur_sect].bits; g_pc_sect = cur_sect;
        st->sect = cur_sect; st->paddr = st->addr; st->addr = g_pc;
        int is_equ = st->op && (!strcasecmp(st->op, ".set") || !strcasecmp(st->op, ".equ"));
        int is_us = st->op && !strcasecmp(st->op, ".usect");
        if (st->op && !sects[cur_sect].is_bss && (sects[cur_sect].bits & 15)) {
            const char *o = st->op;
            if (o[0] != '.' || !strcasecmp(o, ".word") || !strcasecmp(o, ".int") || !strcasecmp(o, ".long"))
                emit_bits(0, 16 - (int)(sects[cur_sect].bits & 15));
            g_pc = sects[cur_sect].bits; st->addr = g_pc;
        }
        if (st->label && !(isalnum((unsigned char)st->label[0]) || strchr("_$.?@", st->label[0]))) { err("ILLEGAL LABEL"); }
        else if (st->label && !is_equ && !is_us) define_label(st, st->label);
        if (st->op) {
            if (st->op[0] == '.') directive(st);
            else {
                int id = insn_lookup(st->op);
                if (id < 0) { if (emit) err("INVALID OPCODE"); }
                else insn_emit(id, st->args, st);
            }
        }
        st->size = sects[cur_sect].bits - g_pc;
        if (emit && getenv("GSPA_DUMP")) fprintf(stderr, "%s %d %d %08llx %llu %d %s\n", st->file, st->line, st->sect, (unsigned long long)st->addr, (unsigned long long)st->size, st->hide, st->label ? st->label : "-");
    }
    g_end_pad = -1;
    for (int i = 0; i < nsects; i++) if (!sects[i].is_bss && (sects[i].bits & 15)) { int c = cur_sect; cur_sect = i; emit_bits(0, 16 - (int)(sects[i].bits & 15)); cur_sect = c; if (i == cur_sect) g_end_pad = (long long)sects[i].bits; }   /* sections end on a word boundary */
    cur_stmt = NULL;
}

/* 16-bit PC-relative displacement to an external symbol: stored value compensates the section-relative linker math */
void emit_pcrel(Val *v, u64 next_pc) {
    u32 at = (u32)sects[cur_sect].bits;
    if (g_walk_emit) { if (v->k == V_REL) add_reloc(at, v->sect, NULL, 031); else add_reloc(at, -1, v->sym, 031); }
    emit_bits((u64)(-(i64)(next_pc / 16) + v->v / 16) & 0xffff, 16);
}

/* ------------------------------------------------------------------ */
/* Probe layout for the pre-processor.  The original GSPA resolves a .IF in its
   single pass 1 with a live location counter, so a label read above the .IF
   already has its pass-1 address there:
       tab   .long a,b
       here  .long c
             .if  (here-tab)/32 != 2      ; original: 2, constant
   This pre-processor sees .IF before any layout exists, so such a label was
   undefined (0).  walk_probe_begin() runs a pass-1-like walk over the
   statements read so far; walk_probe_end() puts back everything it touched
   (symbols, statement results, sections, size-change counters, symbol order),
   so the real walks run exactly as they would have without it. */
typedef struct { SymKind kind; int sect, rel, is_def, stamp, defidx, undef_used, undef_err; i64 val, pval; Sym *alias; } PSym;
typedef struct { int szmode, sect; u64 addr, paddr, size; } PStmt;
int g_probe;
extern int g_sechg[64], g_secjmp[64], g_jumps_seen;
static PSym *p_sym; static PStmt *p_st; static int p_nsym, p_nst, p_cap_sym, p_cap_st;
static u64 p_bits[MAXSECT_]; static int p_nrel[MAXSECT_], p_nsects;
static int p_walk_id, p_emit, p_quiet, p_changed, p_cur_sect, p_cur_idx, p_szchg, p_szimm, p_jumps, p_pc_sect;
static int p_sechg[64], p_secjmp[64]; static Stmt *p_cur_stmt; static u64 p_pc;

void walk_probe_begin(void) {
    sections_init();
    if (nsyms_total > p_cap_sym) { p_cap_sym = nsyms_total * 2 + 64; p_sym = xrealloc(p_sym, p_cap_sym * sizeof *p_sym); }
    if (nstmts > p_cap_st) { p_cap_st = nstmts * 2 + 64; p_st = xrealloc(p_st, p_cap_st * sizeof *p_st); }
    p_nsym = nsyms_total; p_nst = nstmts;
    for (int i = 0; i < p_nsym; i++) { Sym *s = sym_order[i]; PSym *q = &p_sym[i];
        q->kind = s->kind; q->sect = s->sect; q->rel = s->rel; q->is_def = s->is_def; q->stamp = s->stamp; q->defidx = s->defidx;
        q->undef_used = s->undef_used; q->undef_err = s->undef_err; q->val = s->val; q->pval = s->pval; q->alias = s->alias; }
    for (int i = 0; i < p_nst; i++) { Stmt *t = &stmts[i]; PStmt *q = &p_st[i];
        q->szmode = t->szmode; q->sect = t->sect; q->addr = t->addr; q->paddr = t->paddr; q->size = t->size; }
    p_nsects = nsects;
    for (int i = 0; i < nsects; i++) { p_bits[i] = sects[i].bits; p_nrel[i] = sects[i].nrel; }
    p_walk_id = walk_id; p_emit = g_walk_emit; p_quiet = g_quiet_err; p_changed = g_changed; p_cur_sect = cur_sect;
    p_cur_idx = g_cur_idx; p_szchg = g_szchg; p_szimm = g_szimm; p_jumps = g_jumps_seen; p_cur_stmt = cur_stmt;
    p_pc = g_pc; p_pc_sect = g_pc_sect;
    memcpy(p_sechg, g_sechg, sizeof p_sechg); memcpy(p_secjmp, g_secjmp, sizeof p_secjmp);

    g_probe = 1; walk_id = 1; g_walk_emit = 0; g_quiet_err = 1; g_changed = 0;
    for (int i = 0; i < nsects; i++) { sects[i].bits = 0; sects[i].nrel = 0; }
    cur_sect = 0;
    for (int i = 0; i < nstmts; i++) {
        Stmt *st = &stmts[i];
        cur_stmt = st; g_cur_idx = i;
        g_pc = sects[cur_sect].bits; g_pc_sect = cur_sect;
        st->sect = cur_sect; st->addr = g_pc;
        int is_equ = st->op && (!strcasecmp(st->op, ".set") || !strcasecmp(st->op, ".equ"));
        int is_us = st->op && !strcasecmp(st->op, ".usect");
        if (st->op && !sects[cur_sect].is_bss && (sects[cur_sect].bits & 15)) {
            const char *o = st->op;
            if (o[0] != '.' || !strcasecmp(o, ".word") || !strcasecmp(o, ".int") || !strcasecmp(o, ".long"))
                emit_bits(0, 16 - (int)(sects[cur_sect].bits & 15));
            g_pc = sects[cur_sect].bits; st->addr = g_pc;
        }
        if (st->label && (isalnum((unsigned char)st->label[0]) || strchr("_$.?@", st->label[0])) && !is_equ && !is_us) define_label(st, st->label);
        if (st->op) {
            if (st->op[0] == '.') directive(st);
            else { int id = insn_lookup(st->op); if (id >= 0) insn_emit(id, st->args, st); }
        }
        st->size = sects[cur_sect].bits - g_pc;
    }
    /* the .IF is evaluated by the caller with walk_id == 1, so the labels just
       defined read as current, not stale */
    cur_stmt = p_cur_stmt; g_cur_idx = -1;
}

void walk_probe_end(void) {
    for (int i = 0; i < nsyms_total; i++) { Sym *s = sym_order[i];
        if (i < p_nsym) { PSym *q = &p_sym[i];
            s->kind = q->kind; s->sect = q->sect; s->rel = q->rel; s->is_def = q->is_def; s->stamp = q->stamp; s->defidx = q->defidx;
            s->undef_used = q->undef_used; s->undef_err = q->undef_err; s->val = q->val; s->pval = q->pval; s->alias = q->alias; }
        else { s->kind = SY_NONE; s->sect = -1; s->rel = 0; s->is_def = 0; s->stamp = 0; s->defidx = 1 << 30;
            s->undef_used = 0; s->undef_err = 0; s->val = 0; s->pval = 0; s->alias = NULL; }
    }
    for (int i = 0; i < p_nst; i++) { Stmt *t = &stmts[i]; PStmt *q = &p_st[i];
        t->szmode = q->szmode; t->sect = q->sect; t->addr = q->addr; t->paddr = q->paddr; t->size = q->size; }
    for (int i = 0; i < nsects; i++) { sects[i].bits = i < p_nsects ? p_bits[i] : 0; sects[i].nrel = i < p_nsects ? p_nrel[i] : 0; }
    walk_id = p_walk_id; g_walk_emit = p_emit; g_quiet_err = p_quiet; g_changed = p_changed; cur_sect = p_cur_sect;
    g_cur_idx = p_cur_idx; g_szchg = p_szchg; g_szimm = p_szimm; g_jumps_seen = p_jumps; cur_stmt = p_cur_stmt;
    g_pc = p_pc; g_pc_sect = p_pc_sect;
    memcpy(g_sechg, p_sechg, sizeof p_sechg); memcpy(g_secjmp, p_secjmp, sizeof p_secjmp);
    g_probe = 0;
}
