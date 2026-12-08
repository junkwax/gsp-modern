/* gspa: pre-processor (macros/conditionals/includes) and assembly walk.  GPL-2.0-or-later */
#include "gspa.h"
#include <dirent.h>
#include <sys/stat.h>

Stmt *stmts; int nstmts, capstmts;
Section sects[MAXSECT_]; int nsects;
int cur_sect;
u64 g_pc; int g_pc_sect;
int g_walk_emit, g_changed;
char *g_filename;
int g_end_seen;
char *g_incdirs[16]; int g_nincdirs;
extern int g_quiet_err;

/* ------------------------------------------------------------------ */
/* case-insensitive file lookup                                        */
static char *ci_path(const char *name) {
    char *s = xstrdup(name); struct stat st;
    for (char *p = s; *p; p++) if (*p == '\\') *p = '/';
    if (stat(s, &st) == 0) return s;
    char *out = xcalloc(strlen(s) + 8, 1);
    char *cp = xstrdup(s), *save = NULL, *tok;
    if (s[0] == '/') strcpy(out, "/");
    for (tok = strtok_r(cp, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
        const char *dir = out[0] ? out : "."; DIR *d = opendir(dir); char probe[1024]; int found = 0;
        if (!strcmp(tok, ".") || !strcmp(tok, "..")) { strcpy(probe, tok); found = 1; }
        else if (d) { struct dirent *e; while ((e = readdir(d))) if (!strcasecmp(e->d_name, tok)) { strcpy(probe, e->d_name); found = 1; break; } }
        if (d) closedir(d);
        if (!found) strcpy(probe, tok);
        if (out[0] && out[strlen(out) - 1] != '/') strcat(out, "/");
        strcat(out, probe);
    }
    free(cp); free(s);
    return out;
}
static char *read_text(const char *path, size_t *len) {
    FILE *f = fopen(path, "rb"); if (!f) return NULL;
    fseek(f, 0, SEEK_END); long n = ftell(f); fseek(f, 0, SEEK_SET);
    char *b = xmalloc(n + 1); if (fread(b, 1, n, f) != (size_t)n) { fclose(f); free(b); return NULL; }
    fclose(f); b[n] = 0; for (long k = 0; k < n; k++) if (b[k] == 0x1a) b[k] = ' '; *len = n; return b;
}
char *find_file(const char *name) {
    char *p = ci_path(name); FILE *f = fopen(p, "rb");
    if (f) { fclose(f); return p; }
    free(p);
    for (int i = 0; i < g_nincdirs; i++) {
        char buf[1024]; snprintf(buf, sizeof buf, "%s/%s", g_incdirs[i], name);
        p = ci_path(buf); f = fopen(p, "rb"); if (f) { fclose(f); return p; } free(p);
    }
    return NULL;
}

/* ------------------------------------------------------------------ */
/* substitution symbols                                                */
typedef struct { char *name; char *text; } SubEnt;
static SubEnt *subs; static int nsubs, capsubs;
static void sub_push(const char *name, const char *text) {
    if (nsubs == capsubs) { capsubs = capsubs ? capsubs * 2 : 64; subs = xrealloc(subs, capsubs * sizeof *subs); }
    subs[nsubs].name = xstrdup(name); subs[nsubs].text = xstrdup(text); nsubs++;
}
static void sub_pop_to(int n) { while (nsubs > n) { nsubs--; free(subs[nsubs].name); free(subs[nsubs].text); } }
static SubEnt *gsubs; static int ngsubs, capgsubs;
static SubEnt *sub_find(const char *name, int len) {
    for (int i = nsubs - 1; i >= 0; i--) if ((int)strlen(subs[i].name) == len && !strncmp(subs[i].name, name, len)) return &subs[i];
    for (int i = 0; i < ngsubs; i++) if ((int)strlen(gsubs[i].name) == len && !strncmp(gsubs[i].name, name, len)) return &gsubs[i];
    return NULL;
}
static void sub_set(const char *name, const char *text) {
    SubEnt *e = sub_find(name, (int)strlen(name));
    if (e) { free(e->text); e->text = xstrdup(text); return; }
    if (ngsubs == capgsubs) { capgsubs = capgsubs ? capgsubs * 2 : 64; gsubs = xrealloc(gsubs, capgsubs * sizeof *gsubs); }
    gsubs[ngsubs].name = xstrdup(name); gsubs[ngsubs].text = xstrdup(text); ngsubs++;
}

/* ":name:", ":name.S:", ":name(i):", ":name(i,n):"  -> returns end pointer after closing colon, appends text to o; NULL if not a substitution */
static const char *colon_subst(const char *p, Str *o);
static char *subst_line(const char *line, int uniq);

static const char *colon_subst(const char *p, Str *o) {
    const char *e = p + 1;
    if (!is_ident_start((unsigned char)*e)) return NULL;
    while (is_ident_char((unsigned char)*e)) e++;
    int nlen = (int)(e - p - 1);
    SubEnt *s = sub_find(p + 1, nlen);
    if (*e == '.') { e++; while (isalnum((unsigned char)*e)) e++; }
    const char *sub = NULL, *sub_end = NULL;
    if (*e == '(') {
        int d = 0; const char *q = e;
        for (; *q; q++) { if (*q == '(') d++; else if (*q == ')') { d--; if (!d) break; } }
        if (!*q) return NULL;
        sub = e + 1; sub_end = q; e = q + 1;
    }
    if (*e != ':' || !s) return NULL;
    if (!sub) { st_puts(o, s->text); return e + 1; }
    char *argtxt = xstrndup(sub, sub_end - sub); char *av[3]; int na = split_args(argtxt, av, 3);
    i64 idx = 1, cnt = 1; int ok = 1;
    for (int i = 0; i < na && i < 2; i++) {
        char *t = subst_line(av[i], 0); i64 v;
        if (expr_abs(t, &v)) { if (i == 0) idx = v; else cnt = v; } else ok = 0;
        free(t);
    }
    size_t tl = strlen(s->text);
    if (ok && idx >= 1 && (size_t)idx <= tl) { if (idx - 1 + cnt > (i64)tl) cnt = (i64)tl - (idx - 1); st_putn(o, s->text + idx - 1, (int)cnt); }
    for (int i = 0; i < na && i < 3; i++) free(av[i]);
    free(argtxt);
    return e + 1;
}

static char *subst_line(const char *line, int uniq) {
    Str o; st_init(&o);
    const char *p = line; char q = 0;
    while (*p) {
        if (*p == ':') { const char *r = colon_subst(p, &o); if (r) { p = r; continue; } }
        if (q) { if (*p == q) q = 0; st_putc(&o, *p++); continue; }
        if (*p == ';') { st_puts(&o, p); break; }
        if (*p == '"' || *p == '\'') { q = *p; st_putc(&o, *p++); continue; }
        if (is_ident_start((unsigned char)*p)) {
            const char *e = p; while (is_ident_cont((unsigned char)*e)) e++;
            int n = (int)(e - p);
            SubEnt *s = (nsubs || ngsubs) ? sub_find(p, n) : NULL;
            if (s) st_puts(&o, s->text);
            else if ((nsubs || ngsubs) && memchr(p, '.', n) && (s = sub_find(p, (int)((const char *)memchr(p, '.', n) - p))) != NULL && (const char *)memchr(p, '.', n) > p) {
                const char *dot = memchr(p, '.', n); st_puts(&o, s->text); st_putn(&o, dot, (int)(e - dot));
            }
            else if (uniq && p[n - 1] == '?') { st_putn(&o, p, n - 1); char b[16]; snprintf(b, sizeof b, "%04d", uniq); st_puts(&o, b); }
            else if (p[n - 1] == '?') { st_putn(&o, p, n - 1); st_puts(&o, ".0"); }   /* top-level '?' label: counter 0 */
            else st_putn(&o, p, n);
            p = e; continue;
        }
        if (isdigit((unsigned char)*p)) {
            const char *e = p; while (isalnum((unsigned char)*e)) e++;
            st_putn(&o, p, (int)(e - p)); p = e; continue;
        }
        st_putc(&o, *p++);
    }
    return st_take(&o);
}

/* ------------------------------------------------------------------ */
/* macros                                                              */
typedef struct Macro { char *name; int np; char **params; int nl; char **lines; } Macro;
static Macro **macros; static int nmacros, capmacros;
static Macro *macro_find(const char *name) {
    for (int i = nmacros - 1; i >= 0; i--) if (!strcasecmp(macros[i]->name, name)) return macros[i];
    return NULL;
}

/* ------------------------------------------------------------------ */
/* source feed                                                         */
typedef struct Src { char **lines; int n; int i; const char *file; int line0; int is_macro; int stop; int uniq; int flat; } Src;

static void stmt_add(Stmt *s) {
    if (nstmts == capstmts) { capstmts = capstmts ? capstmts * 2 : 4096; stmts = xrealloc(stmts, capstmts * sizeof *stmts); }
    stmts[nstmts++] = *s;
}

typedef struct { int active, taken, parent; } Cond;
static Cond cstack[64]; static int ncond;
static int cond_active(void) { return ncond == 0 || cstack[ncond - 1].active; }
static int macro_counter;
static int g_depth;

static void run_src(Src *src);

/* 1 if the expression names a label defined by a statement read so far */
static int label_ref(const char *a) {
    for (const char *p = a; *p; ) {
        if (is_ident_start((unsigned char)*p) && (p == a || !is_ident_cont((unsigned char)p[-1]))) {
            const char *q = p; while (is_ident_cont((unsigned char)*q)) q++;
            for (int i = 0; i < nstmts; i++)
                if (stmts[i].label && (size_t)(q - p) == strlen(stmts[i].label) && !strncmp(stmts[i].label, p, q - p)) return 1;
            p = q;
        } else p++;
    }
    return 0;
}

void walk_probe_begin(void); void walk_probe_end(void);
static int eval_cond(const char *a) {
    i64 v; int sv = g_quiet_err; g_quiet_err = 1;
    const char *end; Val x; expr_undef_seen = 0; int ok = expr_eval(a, &end, &x, 0);
    if (expr_undef_seen && label_ref(a)) {   /* a label read above: give it its pass-1 address */
        walk_probe_begin();
        expr_undef_seen = 0; ok = expr_eval(a, &end, &x, 0);
        walk_probe_end();
    }
    g_quiet_err = sv;
    v = (ok && x.k == V_ABS) ? x.v : 0;
    return v != 0;
}

static char *strip_quotes(const char *s) {
    size_t n = strlen(s);
    if (n >= 2 && (s[0] == '"' || s[0] == '\'') && s[n - 1] == s[0]) return xstrndup(s + 1, n - 2);
    return xstrdup(s);
}

static int do_include(const char *arg, Src *parent) {
    char *name = strip_quotes(arg);
    char *path = find_file(name);
    if (!path) { free(name); return 0; }
    size_t len; char *buf = read_text(path, &len);
    if (!buf) { free(name); free(path); return 0; }
    int cap = 1024, n = 0; char **lines = xmalloc(cap * sizeof *lines);
    char *p = buf;
    while (*p) {
        char *e = p; while (*e && *e != '\n') e++;
        size_t l = e - p; while (l && p[l - 1] == '\r') l--;
        if (n == cap) { cap *= 2; lines = xrealloc(lines, cap * sizeof *lines); }
        lines[n++] = xstrndup(p, l);
        p = *e ? e + 1 : e;
    }
    free(buf);
    Src s = { lines, n, 0, xstrdup(name), 1, 0, 0, 0 };
    g_depth++;
    run_src(&s);
    g_depth--;
    for (int i = 0; i < n; i++) free(lines[i]);
    free(lines); free(name); free(path);
    (void)parent;
    return 1;
}


/* ---- macro libraries (.mlib): ar archives whose members are macro definition sources ---- */
static char *mlibs[16]; static size_t mlib_len[16]; static int nmlibs;
static char *mlib_member(const char *opname, size_t *mlen) {
    for (int k = 0; k < nmlibs; k++) {
        char *b = mlibs[k]; size_t n = mlib_len[k], p = 8;
        while (p + 60 <= n) {
            char nm[17]; memcpy(nm, b + p, 16); nm[16] = 0;
            char szs[11]; memcpy(szs, b + p + 48, 10); szs[10] = 0; size_t sz = (size_t)atol(szs);
            char *sl = strchr(nm, '/'); if (sl) *sl = 0; else { char *sp = strchr(nm, ' '); if (sp) *sp = 0; }
            char want[256]; snprintf(want, sizeof want, "%s.asm", opname);
            if (!strcasecmp(nm, want) && p + 60 + sz <= n) { *mlen = sz; return b + p + 60; }
            p += 60 + sz + (sz & 1);
        }
    }
    return NULL;
}

static int is_dir(const char *op, const char *d);
static void parse_fields(char *line, char **label, char **op, char **args) {
    /* line already substituted; destructive */
    *label = *op = *args = NULL;
    char *p = line;
    if (!*p || *p == '*' || *p == ';') return;
    if (!isspace((unsigned char)*p)) {
        char *e = p; while (*e && !isspace((unsigned char)*e) && *e != ';' && !(*e == ':' && e > p && !(isalnum((unsigned char)e[1]) || e[1] == '_'))
                        && !(e > p && !strncasecmp(e, ".macro", 6) && (!e[6] || isspace((unsigned char)e[6])))) e++;   /* 'NAME.macro' with no blank */
        char save = *e; *e = 0;
        size_t l = strlen(p); if (l > 1 && p[l - 1] == ':') p[l - 1] = 0;
        *label = xstrdup(p); *e = save; p = e;
        if (*p == ':') p++;                       /* 'LABEL:$MACRO' - the colon ends the label */
    }
    while (*p == ' ' || *p == '\t') p++;
    if (!*p || *p == ';') return;
    char *e = p; while (*e && !isspace((unsigned char)*e) && *e != ';' && !(e > p && p[0] == '.' && *e == '"')) e++;   /* '.string"x"' : the op ends at the quote */
    *op = xstrndup(p, e - p); p = e;
    { size_t ol = strlen(*op); if (ol > 1 && (*op)[ol - 1] == ':' && (*op)[0] != '.') (*op)[ol - 1] = 0; }   /* stray ':' after an opcode is ignored */
    while (*p == ' ' || *p == '\t') p++;
    /* operand field: up to first unquoted blank / ; */
    char q = 0; e = p; int pdepth = 0;
    if (is_dir(*op, ".asg") || is_dir(*op, "$asg")) {      /* whole rest of line up to a comment */
        while (*e && (q || *e != ';')) { if (q) { if (*e == q) q = 0; } else if (*e == '"' || *e == '\'') q = *e; e++; }
        while (e > p && isspace((unsigned char)e[-1])) e--;
        *args = xstrndup(p, e - p); return;
    }
    while (*e) {
        if (q) { if (*e == q) q = 0; }
        else if (*e == '(' || *e == '[') pdepth++;
        else if (*e == ')' || *e == ']') { if (pdepth) pdepth--; }
        else if (*e == '"' || *e == '\'') q = *e;
        else if (*e == ' ' || *e == '\t') {
            const char *n = e; while (*n == ' ' || *n == '\t') n++;
            if (*n && *n != ';' && (pdepth || strchr(",+-*/%&|^<>=!~)", *n) || (e > p && strchr(",+-*/%&|^<>=!~(", e[-1])))) { e = (char *)n; continue; }
            break;
        }
        else if (*e == ';') break;
        e++;
    }
    *args = xstrndup(p, e - p);
}

static int is_dir(const char *op, const char *d) { return op && !strcasecmp(op, d); }

typedef struct { int kind; Src *src; } Cap;

/* capture lines up to a terminator directive; returns number of lines; nested counting */
static int capture_until(Src *src, const char *open1, const char *open2, const char *close1, const char *close2, char ***out) {
    int depth = 1, cap = 16, n = 0; char **ls = xmalloc(cap * sizeof *ls);
    while (src->i < src->n) {
        char *ln = src->lines[src->i++];
        char *t = xstrdup(ln); char *l, *o, *a; parse_fields(t, &l, &o, &a);
        if (o && (is_dir(o, open1) || (open2 && is_dir(o, open2)))) depth++;
        else if (o && (is_dir(o, close1) || (close2 && is_dir(o, close2)))) { depth--; if (!depth) { free(t); free(l); free(o); free(a); break; } }
        free(t); free(l); free(o); free(a);
        if (n == cap) { cap *= 2; ls = xrealloc(ls, cap * sizeof *ls); }
        ls[n++] = xstrdup(ln);
    }
    *out = ls; return n;
}

static void expand_macro(Macro *m, char *args, const char *file, int line, const char *label) {
    char *av[32]; int na = args && *args ? split_args(args, av, 32) : 0; if (na > 32) na = 32;
    int mark = nsubs;
    if (m->np > 0 && na > m->np) {      /* surplus arguments are folded into the last parameter */
        Str j; st_init(&j); st_puts(&j, av[m->np - 1]);
        for (int i = m->np; i < na; i++) { st_putc(&j, ','); st_puts(&j, av[i]); free(av[i]); }
        free(av[m->np - 1]); av[m->np - 1] = st_take(&j); na = m->np;
    }
    for (int i = 0; i < na; i++) { size_t l = strlen(av[i]); if (l >= 2 && av[i][0] == '"' && av[i][l - 1] == '"') { memmove(av[i], av[i] + 1, l - 2); av[i][l - 2] = 0; size_t t = strlen(av[i]); while (t && isspace((unsigned char)av[i][t - 1])) av[i][--t] = 0; size_t lead = 0; while (av[i][lead] && isspace((unsigned char)av[i][lead])) lead++; if (lead) memmove(av[i], av[i] + lead, t - lead + 1); } }
    for (int i = 0; i < m->np; i++) sub_push(m->params[i], i < na ? av[i] : "");
    int uniq = ++macro_counter;
    Src s = { xmalloc((m->nl + 1) * sizeof(char *)), 0, 0, file, line, 1, 0, uniq, 1 };
    if (label) { s.lines[s.n++] = xstrdup(label); }
    for (int i = 0; i < m->nl; i++) s.lines[s.n++] = xstrdup(m->lines[i]);
    /* NOTE: body lines were substituted with the macro parameters above; pass 'uniq' handled */
    { Stmt d; memset(&d, 0, sizeof d); d.file = file; d.line = line; d.hide = 1; d.text = xstrdup(""); stmt_add(&d); }   /* anchors the call's address for the listing */
    g_depth++; if (g_depth > 32) { err("MAXIMUM MACRO NESTING LEVEL EXCEEDED"); g_depth--; }
    else { run_src(&s); g_depth--; }
    for (int i = 0; i < s.n; i++) free(s.lines[i]);
    free(s.lines);
    sub_pop_to(mark);
    for (int i = 0; i < na; i++) free(av[i]);
}

static void run_src(Src *src) {
    while (src->i < src->n && !g_end_seen && !src->stop) {
        char *raw = src->lines[src->i++];
        int lineno = src->flat ? src->line0 : src->line0 + src->i - 1;
        /* strip ^Z */
        size_t rl = strlen(raw); while (rl && (raw[rl - 1] == 0x1a)) rl--;
        char *line;
        if (!cond_active()) {
            /* only look for conditional directives */
            char *t = xstrndup(raw, rl); char *l, *o, *a; parse_fields(t, &l, &o, &a);
            if (o) {
                if (is_dir(o, ".if") || is_dir(o, "$if")) { if (ncond < 63) { cstack[ncond].active = 0; cstack[ncond].taken = 1; cstack[ncond].parent = 0; ncond++; } }
                else if (is_dir(o, ".endif") || is_dir(o, "$endif")) { if (ncond) ncond--; }
                else if (is_dir(o, ".else") || is_dir(o, "$else")) {
                    Cond *c = &cstack[ncond - 1];
                    if (!c->taken && (ncond < 2 || cstack[ncond - 2].active)) { c->active = 1; c->taken = 1; }
                } else if (is_dir(o, ".elseif")) {
                    Cond *c = &cstack[ncond - 1];
                    if (!c->taken && (ncond < 2 || cstack[ncond - 2].active)) {
                        char *sl = subst_line(a ? a : "", 0);
                        if (eval_cond(sl)) { c->active = 1; c->taken = 1; } free(sl);
                    }
                }
            }
            free(t); free(l); free(o); free(a);
            continue;
        }
        {
            char *rc = xstrndup(raw, rl); char *rc2 = xstrdup(rc); char *l0, *o0, *a0; parse_fields(rc2, &l0, &o0, &a0); free(rc2);
            if (o0 && a0 && (is_dir(o0, ".asg") || is_dir(o0, "$asg") || is_dir(o0, ".eval"))) {
                char *av[4]; int n = split_args(a0, av, 4);
                if (n == 2) {
                    char *s0 = subst_line(av[0], src->uniq); Str o; st_init(&o);
                    if (l0) { st_puts(&o, l0); } st_putc(&o, '\t'); st_puts(&o, o0); st_putc(&o, '\t'); st_puts(&o, s0); st_putc(&o, ','); st_puts(&o, av[1]);
                    line = st_take(&o); free(s0);
                } else line = subst_line(rc, src->uniq);
                for (int i = 0; i < n && i < 4; i++) free(av[i]);
            } else line = subst_line(rc, src->uniq);
            free(rc); free(l0); free(o0); free(a0);
        }
        { /* subst_line copies; free temp */ }
        char *work = xstrdup(line);
        char *label, *op, *args;
        /* macro definition must see the unsubstituted line, so parse raw first for .macro */
        char *rawc = xstrndup(raw, rl); char *rl_, *ro, *ra; parse_fields(rawc, &rl_, &ro, &ra);
        if (ro && (is_dir(ro, ".macro") || is_dir(ro, "$macro"))) {
            Macro *m = xcalloc(1, sizeof *m);
            m->name = xstrdup(rl_ ? rl_ : "");
            char *pv[32]; int np = ra && *ra ? split_args(ra, pv, 32) : 0; if (np > 32) np = 32;
            m->np = np; m->params = xmalloc((np + 1) * sizeof(char *)); for (int i = 0; i < np; i++) m->params[i] = pv[i];
            char **body; m->nl = capture_until(src, ".macro", "$macro", ".endm", "$endm", &body); m->lines = body;
            if (!m->name[0]) err("MISSING MACRO NAME");
            if (nmacros == capmacros) { capmacros = capmacros ? capmacros * 2 : 64; macros = xrealloc(macros, capmacros * sizeof *macros); }
            macros[nmacros++] = m;
            free(rawc); free(rl_); free(ro); free(ra); free(work); free(line);
            continue;
        }
        free(rawc); free(rl_); free(ro); free(ra);
        parse_fields(work, &label, &op, &args);
        Stmt cs; memset(&cs, 0, sizeof cs); cs.file = src->file; cs.line = lineno;
        cur_stmt = &cs; cs.text = xstrndup(raw, rl);

        if (!op) {
            if (label) { Stmt s = cs; s.label = label; s.text = xstrdup(cs.text); s.line = lineno; s.hide = src->is_macro; stmt_add(&s); }
            free(op); free(args); free(work); free(line); free(cs.text);
            continue;
        }
        /* meta directives */
        if (is_dir(op, ".if") || is_dir(op, "$if")) {
            if (label) { Stmt s = cs; s.label = xstrdup(label); s.text = xstrdup(cs.text); s.hide = src->is_macro; stmt_add(&s); }   /* a label on a .IF line is still defined */
            int v = eval_cond(args ? args : "");
            if (!src->is_macro) { Stmt s = cs; s.op = xstrdup(".if"); s.args = xstrdup(args ? args : ""); s.text = xstrdup(cs.text); stmt_add(&s); }
            if (ncond < 63) { cstack[ncond].active = v; cstack[ncond].taken = v; cstack[ncond].parent = 1; ncond++; }
            goto next;
        }
        if (is_dir(op, ".elseif") || is_dir(op, ".else") || is_dir(op, "$else")) {
            /* reached while active => previous branch taken: switch off */
            if (ncond) { cstack[ncond - 1].active = 0; cstack[ncond - 1].taken = 1; } else err(".ELSE OR .ELSEIF NEEDS CORRESPONDING .IF");
            goto next;
        }
        if (is_dir(op, ".endif") || is_dir(op, "$endif")) { if (ncond) ncond--; goto next; }
        if (is_dir(op, ".endm") || is_dir(op, "$endm")) { err("UNEXPECTED .ENDM DIRECTIVE ENCOUNTERD"); goto next; }
        if (is_dir(op, ".mexit")) { src->stop = 1; goto next; }
        if (is_dir(op, ".loop") || is_dir(op, "$loop")) {
            char **body; int nb = capture_until(src, ".loop", "$loop", ".endloop", "$endloop", &body);
            i64 cnt = 0; { const char *end; Val x; int sv = g_quiet_err; g_quiet_err = 1; if (expr_eval(args ? args : "1", &end, &x, 0) && x.k == V_ABS) cnt = x.v; g_quiet_err = sv; }
            if (cnt > 100000) cnt = 100000;
            for (i64 k = 0; k < cnt && !g_end_seen; k++) {
                Src ls = { body, nb, 0, src->file, lineno, src->is_macro, 0, src->uniq, 1 };
                run_src(&ls);
                if (ls.stop) break;
            }
            for (int i = 0; i < nb; i++) free(body[i]);
            free(body);
            goto next;
        }
        if (is_dir(op, ".break") || is_dir(op, "$break")) {
            if (!args || !*args || eval_cond(args)) src->stop = 1;
            goto next;
        }
        if (is_dir(op, ".asg") || is_dir(op, "$asg")) {
            char *av[4]; int n = args ? split_args(args, av, 4) : 0;
            if (n >= 2) { char *t = strip_quotes(av[0]); sub_set(av[1], t); free(t); }
            for (int i = 0; i < n && i < 4; i++) free(av[i]);
            goto next;
        }
        if (is_dir(op, ".eval")) {
            char *av[4]; int n = args ? split_args(args, av, 4) : 0;
            if (n >= 2) {
                i64 v = 0; const char *end; Val x;
                if (expr_eval(av[0], &end, &x, 0)) v = x.v;
                char b[32]; snprintf(b, sizeof b, "%lld", (long long)v); sub_set(av[1], b);
            }
            for (int i = 0; i < n && i < 4; i++) free(av[i]);
            goto next;
        }
        if (is_dir(op, ".var") || is_dir(op, "$var")) {
            char *av[16]; int n = args ? split_args(args, av, 16) : 0;
            for (int i = 0; i < n && i < 16; i++) { sub_push(av[i], ""); free(av[i]); }
            goto next;
        }
        if (is_dir(op, ".include") || is_dir(op, ".copy") || is_dir(op, "include") || is_dir(op, "copy")) {
            if (label) { Stmt s = cs; s.label = xstrdup(label); s.text = xstrdup(cs.text); stmt_add(&s); }
            if (!do_include(args ? args : "", src)) { Stmt s = cs; s.op = xstrdup(".include"); s.args = xstrdup(""); s.text = xstrdup(cs.text); s.hide = src->is_macro; stmt_add(&s); }
            goto next;
        }
        if (is_dir(op, ".mlib")) {
            char *ln = strip_quotes(args ? args : ""); char *lp = find_file(ln);
            if (!lp) { Stmt s = cs; s.op = xstrdup(".mlib"); s.args = xstrdup(""); s.text = xstrdup(cs.text); stmt_add(&s); }
            else if (nmlibs < 16) { size_t ll; char *lb = read_text(lp, &ll); if (lb && ll > 8 && !memcmp(lb, "!<arch>", 7)) { mlibs[nmlibs] = lb; mlib_len[nmlibs++] = ll; } }
            free(lp); free(ln);
            goto next;
        }
        if (is_dir(op, ".emsg") || is_dir(op, ".wmsg") || is_dir(op, ".mmsg")) {
            char *t = strip_quotes(args ? args : "");
            if (is_dir(op, ".emsg")) { printf("\t%s\n\"%s\", line %d: ** USER ERROR **\n  %s\n\n", cs.text, src->file, lineno, t); g_errors++; }
            else if (is_dir(op, ".wmsg")) { printf("\t%s\n\"%s\", line %d: ** USER WARNING **\n  %s\n\n", cs.text, src->file, lineno, t); g_warnings++; }
            free(t); goto next;
        }
        if (is_dir(op, ".end")) { g_end_seen = 1; goto next; }
        /* register alias: NAME .set a13 */
        if (label && args && (is_dir(op, ".set") || is_dir(op, ".equ") || is_dir(op, "set") || is_dir(op, "equ"))) {
            const char *r = args; int isreg = 0;
            if (!strcasecmp(r, "sp")) isreg = 1;
            else if ((r[0] == 'a' || r[0] == 'A' || r[0] == 'b' || r[0] == 'B') && isdigit((unsigned char)r[1])) { int n = atoi(r + 1); isreg = n <= 15 && strlen(r) == (n > 9 ? 3u : 2u); }
            if (isreg) { sub_set(label, args); goto next; }
        }
        /* macro call? */
        {
            Macro *m = macro_find(op);
            if (!m && nmlibs && op[0] != '.' && insn_lookup(op) < 0) {
                size_t ml; char *mb = mlib_member(op, &ml);
                if (mb) {
                    char *copy = xmalloc(ml + 1); memcpy(copy, mb, ml); copy[ml] = 0;
                    int cap = 256, n = 0; char **lines = xmalloc(cap * sizeof *lines); char *p = copy;
                    while (*p) { char *e = p; while (*e && *e != '\n') e++; size_t l = e - p; while (l && p[l - 1] == '\r') l--;
                        if (n == cap) { cap *= 2; lines = xrealloc(lines, cap * sizeof *lines); } lines[n++] = xstrndup(p, l); p = *e ? e + 1 : e; }
                    Src ls = { lines, n, 0, "macro library", 1, 0, 0, 0, 0 };
                    int save_nc = ncond; run_src(&ls); ncond = save_nc;
                    for (int i = 0; i < n; i++) free(lines[i]);
                    free(lines); free(copy);
                    m = macro_find(op);
                }
            }
            if (m) { expand_macro(m, args, src->file, lineno, label); goto next; }
        }
        /* ordinary statement */
        {
            Stmt s; memset(&s, 0, sizeof s);
            if (op[0] != '.') {
                static const char *dotless[] = { "equ", "set", "bss", "text", "data", "byte", "word", "string", "even", "align", "ref", "def", "end", "title", "list", "page", "option", "field", "globl", "global", "sect", "file", "space", "long", "int", NULL };
                for (int k = 0; dotless[k]; k++) if (!strcasecmp(op, dotless[k]) && (k < 2 || insn_lookup(op) < 0)) { char *n2 = xmalloc(strlen(op) + 2); n2[0] = '.'; strcpy(n2 + 1, op); free(op); op = n2; break; }
            }
            s.label = label; label = NULL; s.op = op; op = NULL; s.args = args ? args : xstrdup(""); args = NULL;
            s.file = src->file; s.line = lineno; s.text = cs.text; cs.text = NULL; s.hide = src->is_macro;
            if (s.op && (!strcasecmp(s.op, ".set") || !strcasecmp(s.op, ".equ")) && s.label) equ_now(s.label, s.args);
            stmt_add(&s);
        }
    next:
        free(label); free(op); free(args); free(work); free(line); free(cs.text);
        cur_stmt = NULL;
    }
}

void pre_run(const char *srcfile) {
    size_t len; char *path = find_file(srcfile);
    char *buf = path ? read_text(path, &len) : NULL;
    if (!buf) { printf(">> cannot open source file : %s\n", srcfile); exit(1); }
    int cap = 4096, n = 0; char **lines = xmalloc(cap * sizeof *lines);
    char *p = buf;
    while (*p) {
        char *e = p; while (*e && *e != '\n') e++;
        size_t l = e - p; while (l && p[l - 1] == '\r') l--;
        if (n == cap) { cap *= 2; lines = xrealloc(lines, cap * sizeof *lines); }
        lines[n++] = xstrndup(p, l);
        p = *e ? e + 1 : e;
    }
    free(buf);
    Src s = { lines, n, 0, xstrdup(srcfile), 1, 0, 0, 0 };
    g_end_seen = 0;
    run_src(&s);
    if (ncond) err("MISSING .ENDIF DIRECTIVE");
}
