/* SPDX-License-Identifier: GPL-2.0-or-later */
/* Map file writer (format matches GSPLNK 6.10) */
#include "gsplnk.h"
#include <stdlib.h>
#include <time.h>

static FILE *mf;
#define NL "\r\n"

typedef struct PieceOut { ISec *s; } PieceOut;

static int cmp_piece_off(const void *a, const void *b)
{
    const ISec *x = *(ISec *const *)a, *y = *(ISec *const *)b;
    if (x->off != y->off) return x->off < y->off ? -1 : 1;
    return 0;
}

static u32 os_fill(OSec *os)
{
    return os->has_fill ? os->fill : (g_opt.have_fill ? g_opt.fill : 0);
}

static void put_attr(u32 a)
{
    fprintf(mf, "%c%c%c%c", a & 1 ? 'R' : ' ', a & 2 ? 'W' : ' ', a & 8 ? 'I' : ' ', a & 4 ? 'X' : ' ');
}

static int cmp_gname(const void *a, const void *b)
{
    return strcmp((*(GSym *const *)a)->name, (*(GSym *const *)b)->name);
}
static int cmp_gaddr(const void *a, const void *b)
{
    const GSym *x = *(GSym *const *)a, *y = *(GSym *const *)b;
    int xu = !x->defined, yu = !y->defined;
    if (xu != yu) return xu ? -1 : 1;
    if (x->addr != y->addr) return x->addr < y->addr ? -1 : 1;
    return strcmp(x->name, y->name);
}

void write_map(void)
{
    if (!g_opt.mapfile) return;
    mf = fopen(g_opt.mapfile, "wb");
    if (!mf) { lnk_error("could not create map file %s", g_opt.mapfile); return; }
    time_t t = time(NULL);
    const char *sde = getenv("SOURCE_DATE_EPOCH");
    if (sde) t = (time_t)strtoull(sde, NULL, 10);
    struct tm *tm = localtime(&t);
    char ds[64]; strftime(ds, sizeof ds, "%a %b %d %H:%M:%S %Y", tm);

    fprintf(mf, "*****************************************************" NL);
    fprintf(mf, "TMS340 COFF Linker           Version 6.10" NL);
    fprintf(mf, "*****************************************************" NL);
    fprintf(mf, "%s" NL NL, ds);
    fprintf(mf, "OUTPUT FILE NAME:   <%s>" NL, g_opt.outfile);
    const char *en = g_opt.entry ? g_opt.entry : "_c_int00";
    GSym *eg = gsym_lookup(en);
    if (eg && eg->defined) fprintf(mf, "ENTRY POINT SYMBOL: \"%s\"  address: %08llx" NL, en, (unsigned long long)eg->addr);
    else fprintf(mf, "ENTRY POINT SYMBOL: 0" NL);
    fprintf(mf, NL NL "MEMORY CONFIGURATION" NL NL);
    fprintf(mf, "           name      origin     length     attributes     fill" NL);
    fprintf(mf, "         --------   --------   ---------   ----------   --------" NL);
    int lastpage = -1;
    int multipage = 0;
    for (size_t i = 0; i < g_memlist.n; i++) if (g_memlist.v[i]->page != 0) multipage = 1;
    for (size_t i = 0; i < g_memlist.n; i++) {
        Memory *m = g_memlist.v[i];
        if (!strcmp(m->name, "*dfltmem")) continue;
        if (multipage && m->page != lastpage) { fprintf(mf, NL "PAGE %d: " NL NL, m->page); lastpage = m->page; }
        fprintf(mf, "         %-8.8s   %08llx   %llx%08llx      ", m->name, (unsigned long long)m->org,
                (unsigned long long)(m->len >> 32), (unsigned long long)(m->len & 0xffffffffu));
        put_attr(m->attr);
        fprintf(mf, "      ");
        if (m->has_fill) fprintf(mf, "%08x", m->fill);
        fprintf(mf, NL);
    }
    fprintf(mf, NL NL "SECTION ALLOCATION MAP" NL NL);
    fprintf(mf, " output                                  attributes/" NL);
    fprintf(mf, "section   page    origin      length       input sections" NL);
    fprintf(mf, "--------  ----  ----------  ----------   ----------------" NL);
    for (size_t i = 0; i < g_outsecs.n; i++) {
        OSec *os = g_outsecs.v[i];
        fprintf(mf, "%-8.8s   %-2d   %08llx    %08llx     ", os->name, os->mempage, (unsigned long long)os->paddr, (unsigned long long)os->size);
        if (os->type == ST_DSECT) fprintf(mf, "DSECT");
        else if (os->type == ST_COPY) fprintf(mf, "COPY SECTION");
        else if (os->type == ST_NOLOAD) fprintf(mf, "NOLOAD SECTION");
        else if (!os->initialized) fprintf(mf, "UNINITIALIZED");
        if (os->paddr != os->vaddr && os->size) fprintf(mf, "RUN ADDR = %08llx", (unsigned long long)os->vaddr);
        fprintf(mf, NL);
        /* pieces sorted by offset */
        size_t n = 0;
        ISec **ps = xmalloc((os->inputs.n + 1) * sizeof *ps);
        for (size_t k = 0; k < os->inputs.n; k++) if (os->inputs.v[k]->size) ps[n++] = os->inputs.v[k];
        qsort(ps, n, sizeof *ps, cmp_piece_off);
        u64 cur = 0;
        for (size_t k = 0; k < n; k++) {
            ISec *s = ps[k];
            if (s->off > cur)
                fprintf(mf, "                  %08llx    %08llx     --HOLE-- [fill = %08x]" NL,
                        (unsigned long long)(os->paddr + cur), (unsigned long long)(s->off - cur), os_fill(os));
            const char *dn = s->obj->disp;                      /* the original prints no directory part */
            for (const char *q = dn; *q; q++) if (*q == '/' || *q == '\\' || *q == ':') dn = q + 1;
            fprintf(mf, "                  %08llx    %08llx     %s (%.8s)" NL,
                    (unsigned long long)(os->paddr + s->off), (unsigned long long)s->size, dn, s->name);
            cur = s->off + s->size;
        }
        if (os->size > cur && n)
            fprintf(mf, "                  %08llx    %08llx     --HOLE-- [fill = %08x]" NL,
                    (unsigned long long)(os->paddr + cur), (unsigned long long)(os->size - cur), os_fill(os));
        free(ps);
        fprintf(mf, NL);
    }
    fprintf(mf, NL "GLOBAL SYMBOLS" NL NL);
    fprintf(mf, "address  name                             address  name" NL);
    fprintf(mf, "-------- ----                             -------- ----" NL);
    size_t cnt = 0;
    GSym **all; { size_t tot; all = gsym_sorted(&tot);
        size_t k = 0;
        for (size_t i = 0; i < tot; i++) if ((all[i]->defined && all[i]->addr_valid) || (!all[i]->defined && all[i]->refed)) all[k++] = all[i];
        cnt = k; }
    GSym **byname = xmalloc((cnt + 1) * sizeof *byname), **byaddr = xmalloc((cnt + 1) * sizeof *byaddr);
    memcpy(byname, all, cnt * sizeof *all); memcpy(byaddr, all, cnt * sizeof *all);
    qsort(byname, cnt, sizeof *byname, cmp_gname);
    qsort(byaddr, cnt, sizeof *byaddr, cmp_gaddr);
    for (size_t i = 0; i < cnt; i++)
    {
        char a1[16], a2[16];
        if (byname[i]->defined) snprintf(a1, sizeof a1, "%08llx", (unsigned long long)byname[i]->addr); else strcpy(a1, "UNDEFED ");
        if (byaddr[i]->defined) snprintf(a2, sizeof a2, "%08llx", (unsigned long long)byaddr[i]->addr); else strcpy(a2, "UNDEFED ");
        fprintf(mf, "%s %-32s %s %s" NL, a1, byname[i]->name, a2, byaddr[i]->name);
    }
    fprintf(mf, NL "[%zu symbols]" NL, cnt);
    free(all); free(byname); free(byaddr);
    fclose(mf);
}
