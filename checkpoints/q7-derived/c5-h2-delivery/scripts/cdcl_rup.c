
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>

typedef struct {
    int *lits;
    int len;
    int id;
    int learned;
} Clause;

typedef struct {
    int *data;
    int len, cap;
} Vec;

static void vec_push(Vec *v, int x) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->data = (int*)realloc(v->data, (size_t)v->cap * sizeof(int));
    }
    v->data[v->len++] = x;
}

static int nvars = 0;
static Clause *clauses = NULL;
static int nclauses = 0, ccap = 0;
static int next_cid = 1;

// Watch lists indexed by lit2idx(lit) = (lit > 0 ? 2*lit : 2*(-lit)+1)
static Vec *watches = NULL;

// Assignment state
static int8_t *val = NULL;    // 0=unass, 1=true, -1=false
static int8_t *phase = NULL;  // saved phase
static int *level = NULL;
static int *reason = NULL;    // clause index, -1 for decision
static int *trail = NULL;
static int trail_len = 0, qhead = 0;
static int *trail_lim = NULL;
static int dlevel = 0;

// VSIDS
static double *activity = NULL;
static double var_inc = 1.0;

// Analysis scratch
static uint8_t *seen = NULL;
static int *learnt = NULL;
static int learnt_len = 0;
static int *ants = NULL;
static int ants_len = 0;
static int *ant_seen = NULL;
static int ant_mark = 1;

static FILE *proof_fp = NULL;
static int conflicts = 0, max_conflicts = 2000000;

static inline int lit2idx(int l) { return l > 0 ? (l << 1) : (((-l) << 1) | 1); }
static inline int lit_val(int l) { int v = val[l > 0 ? l : -l]; return l > 0 ? v : -v; }

static void bump_var(int v) {
    activity[v] += var_inc;
    if (activity[v] > 1e100) {
        for (int i = 1; i <= nvars; i++) activity[i] *= 1e-100;
        var_inc *= 1e-100;
    }
}

static void record_ant(int cidx) {
    if (cidx < 0) return;
    if (ant_seen[cidx] != ant_mark) {
        ant_seen[cidx] = ant_mark;
        ants[ants_len++] = clauses[cidx].id;
    }
}

static int add_clause(int *lits, int len, int learned) {
    if (nclauses == ccap) {
        ccap = ccap ? ccap * 2 : 4096;
        clauses = (Clause*)realloc(clauses, (size_t)ccap * sizeof(Clause));
        ant_seen = (int*)realloc(ant_seen, (size_t)ccap * sizeof(int));
        memset(ant_seen + nclauses, 0, (size_t)(ccap - nclauses) * sizeof(int));
    }
    int idx = nclauses++;
    clauses[idx].lits = (int*)malloc((size_t)(len > 0 ? len : 1) * sizeof(int));
    if (len > 0) memcpy(clauses[idx].lits, lits, (size_t)len * sizeof(int));
    clauses[idx].len = len;
    clauses[idx].id = next_cid++;
    clauses[idx].learned = learned;
    if (len >= 2) {
        vec_push(&watches[lit2idx(-lits[0])], idx);
        vec_push(&watches[lit2idx(-lits[1])], idx);
    }
    return idx;
}

static void enqueue(int lit, int r) {
    int v = lit > 0 ? lit : -lit;
    val[v] = lit > 0 ? 1 : -1;
    phase[v] = val[v];
    level[v] = dlevel;
    reason[v] = r;
    trail[trail_len++] = lit;
}

static void backtrack(int target_lvl) {
    if (dlevel <= target_lvl) return;
    int lim = trail_lim[target_lvl];
    for (int i = trail_len - 1; i >= lim; i--) {
        int v = abs(trail[i]);
        val[v] = 0;
        reason[v] = -1;
    }
    trail_len = lim;
    qhead = lim;
    dlevel = target_lvl;
}

static int propagate(void) {
    while (qhead < trail_len) {
        int p = trail[qhead++];
        Vec *ws = &watches[lit2idx(p)];
        int i = 0, j = 0;
        while (i < ws->len) {
            int cidx = ws->data[i++];
            Clause *c = &clauses[cidx];
            int false_lit = -p;
            if (c->lits[0] == false_lit) {
                c->lits[0] = c->lits[1];
                c->lits[1] = false_lit;
            }
            if (lit_val(c->lits[0]) == 1) {
                ws->data[j++] = cidx;
                continue;
            }
            int found = 0;
            for (int k = 2; k < c->len; k++) {
                if (lit_val(c->lits[k]) != -1) {
                    c->lits[1] = c->lits[k];
                    c->lits[k] = false_lit;
                    vec_push(&watches[lit2idx(-c->lits[1])], cidx);
                    found = 1;
                    break;
                }
            }
            if (found) continue;
            ws->data[j++] = cidx;
            if (lit_val(c->lits[0]) == -1) {
                while (i < ws->len) ws->data[j++] = ws->data[i++];
                ws->len = j;
                return cidx;
            } else {
                enqueue(c->lits[0], cidx);
            }
        }
        ws->len = j;
    }
    return -1;
}

// Collect level-0 reasons for RUP hints in reverse trail order
static void collect_lvl0_ants(int v) {
    if (reason[v] < 0) return;
    record_ant(reason[v]);
}

static int analyze(int confl, int *bt_lvl) {
    learnt_len = 1; // slot 0 reserved for asserting lit
    ants_len = 0;
    ant_mark++;
    int pathC = 0;
    int p = 0;
    int idx = trail_len - 1;
    int seen_list[2048], nseen = 0;

    do {
        record_ant(confl);
        Clause *c = &clauses[confl];
        int start = (p == 0) ? 0 : 1;
        for (int i = start; i < c->len; i++) {
            int q = c->lits[i];
            int v = abs(q);
            if (!seen[v]) {
                seen[v] = 1;
                seen_list[nseen++] = v;
                bump_var(v);
                if (level[v] >= dlevel) {
                    pathC++;
                } else if (level[v] > 0) {
                    learnt[learnt_len++] = q;
                }
            }
        }
        while (!seen[abs(trail[idx])]) idx--;
        p = trail[idx--];
        confl = reason[abs(p)];
        seen[abs(p)] = 0;
        pathC--;
    } while (pathC > 0);
    learnt[0] = -p;

    // Also include level-0 antecedents for any level-0 vars seen (in reverse trail order so RUP checks cleanly)
    if (proof_fp) {
        int lvl0_lim = (dlevel > 0) ? trail_lim[0] : trail_len;
        for (int i = lvl0_lim - 1; i >= 0; i--) {
            int v = abs(trail[i]);
            if (seen[v] && reason[v] >= 0) {
                Clause *rc = &clauses[reason[v]];
                for (int k = 1; k < rc->len; k++) {
                    int rv = abs(rc->lits[k]);
                    if (!seen[rv]) { seen[rv] = 1; seen_list[nseen++] = rv; }
                }
                record_ant(reason[v]);
            }
        }
    }

    for (int i = 0; i < nseen; i++) seen[seen_list[i]] = 0;

    if (learnt_len == 1) {
        *bt_lvl = 0;
    } else {
        int max_i = 1;
        for (int i = 2; i < learnt_len; i++) {
            if (level[abs(learnt[i])] > level[abs(learnt[max_i])]) max_i = i;
        }
        int tmp = learnt[1]; learnt[1] = learnt[max_i]; learnt[max_i] = tmp;
        *bt_lvl = level[abs(learnt[1])];
    }
    var_inc /= 0.95;
    return 1;
}

static int luby(int i) {
    int size = 1, seq = 0;
    while (size < i + 1) { seq++; size = 2 * size + 1; }
    while (size - 1 != i) {
        size = (size - 1) >> 1;
        seq--;
        i = i % size;
    }
    return 1 << seq;
}

static int pick_branch_var(void) {
    int best = 0;
    double best_act = -1.0;
    for (int v = 1; v <= nvars; v++) {
        if (val[v] == 0 && activity[v] > best_act) {
            best_act = activity[v];
            best = v;
        }
    }
    return best;
}

static void emit_proof_line(int cid, int *lits, int len, int *h, int nh) {
    if (!proof_fp) return;
    fprintf(proof_fp, "%d", cid);
    for (int i = 0; i < len; i++) fprintf(proof_fp, " %d", lits[i]);
    fprintf(proof_fp, " 0");
    for (int i = 0; i < nh; i++) fprintf(proof_fp, " %d", h[i]);
    fprintf(proof_fp, " 0\n");
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "Usage: %s <cnf> [lrat_out] [max_conflicts]\n", argv[0]); return 1; }
    FILE *fp = fopen(argv[1], "r");
    if (!fp) { perror("fopen"); return 1; }
    if (argc >= 3 && strcmp(argv[2], "-") != 0) {
        proof_fp = fopen(argv[2], "w");
        if (!proof_fp) { perror("fopen proof"); return 1; }
    }
    if (argc >= 4) max_conflicts = atoi(argv[3]);

    int expected_c = 0;
    char line[4096];
    int buf[2048];
    int orig_unsat = 0;
    int unit_init[2048], nunit = 0, unit_cid[2048];

    while (fgets(line, sizeof(line), fp)) {
        if (line[0] == 'c' || line[0] == '\n') continue;
        if (line[0] == 'p') {
            sscanf(line, "p cnf %d %d", &nvars, &expected_c);
            watches = (Vec*)calloc((size_t)(2 * nvars + 4), sizeof(Vec));
            val = (int8_t*)calloc((size_t)(nvars + 2), 1);
            phase = (int8_t*)calloc((size_t)(nvars + 2), 1);
            level = (int*)calloc((size_t)(nvars + 2), sizeof(int));
            reason = (int*)malloc((size_t)(nvars + 2) * sizeof(int));
            for (int i = 0; i <= nvars; i++) reason[i] = -1;
            trail = (int*)malloc((size_t)(nvars + 2) * sizeof(int));
            trail_lim = (int*)malloc((size_t)(nvars + 2) * sizeof(int));
            activity = (double*)calloc((size_t)(nvars + 2), sizeof(double));
            seen = (uint8_t*)calloc((size_t)(nvars + 2), 1);
            learnt = (int*)malloc((size_t)(nvars + 2) * sizeof(int));
            ants = (int*)malloc(1048576 * sizeof(int));
            continue;
        }
        int len = 0;
        char *p = line;
        while (*p) {
            int x = (int)strtol(p, &p, 10);
            if (x == 0) break;
            buf[len++] = x;
        }
        if (len == 0 && strchr(line, '0')) { orig_unsat = 1; continue; }
        if (len == 0) continue;
        int cidx = add_clause(buf, len, 0);
        if (len == 1) {
            unit_init[nunit] = buf[0];
            unit_cid[nunit] = cidx;
            nunit++;
        }
    }
    fclose(fp);

    if (orig_unsat) {
        if (proof_fp) fclose(proof_fp);
        printf("UNSAT conflicts=0 derived=0\n");
        return 20;
    }

    // Enqueue initial unit clauses
    for (int i = 0; i < nunit; i++) {
        int lv = lit_val(unit_init[i]);
        if (lv == -1) {
            // Immediate conflict at level 0
            if (proof_fp) {
                int h[2] = { clauses[unit_cid[i]].id, clauses[reason[abs(unit_init[i])]].id };
                emit_proof_line(next_cid++, NULL, 0, h, 2);
                fclose(proof_fp);
            }
            printf("UNSAT conflicts=0 derived=1\n");
            return 20;
        }
        if (lv == 0) enqueue(unit_init[i], unit_cid[i]);
    }

    clock_t t0 = clock();
    int restart_idx = 0;
    int next_restart = 100 * luby(restart_idx);
    int derived = 0;

    while (1) {
        int confl = propagate();
        if (confl >= 0) {
            conflicts++;
            if (dlevel == 0) {
                // Emit final empty clause with all level-0 antecedents
                if (proof_fp) {
                    ants_len = 0;
                    ant_mark++;
                    record_ant(confl);
                    Clause *cc = &clauses[confl];
                    for (int k = 0; k < cc->len; k++) seen[abs(cc->lits[k])] = 1;
                    for (int i = trail_len - 1; i >= 0; i--) {
                        int v = abs(trail[i]);
                        if (seen[v] && reason[v] >= 0) {
                            Clause *rc = &clauses[reason[v]];
                            for (int k = 1; k < rc->len; k++) seen[abs(rc->lits[k])] = 1;
                            record_ant(reason[v]);
                        }
                    }
                    emit_proof_line(next_cid++, NULL, 0, ants, ants_len);
                }
                double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
                printf("UNSAT conflicts=%d derived=%d time=%.3fs\n", conflicts, derived + 1, dt);
                if (proof_fp) fclose(proof_fp);
                return 20;
            }
            if (conflicts >= max_conflicts) {
                double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
                printf("TIMEOUT conflicts=%d time=%.3fs\n", conflicts, dt);
                if (proof_fp) fclose(proof_fp);
                return 0;
            }
            int bt_lvl = 0;
            analyze(confl, &bt_lvl);
            backtrack(bt_lvl);
            int nc = add_clause(learnt, learnt_len, 1);
            derived++;
            emit_proof_line(clauses[nc].id, learnt, learnt_len, ants, ants_len);
            enqueue(learnt[0], nc);
        } else {
            if (conflicts >= next_restart) {
                backtrack(0);
                restart_idx++;
                next_restart = conflicts + 100 * luby(restart_idx);
            }
            int v = pick_branch_var();
            if (v == 0) {
                double dt = (double)(clock() - t0) / CLOCKS_PER_SEC;
                printf("SAT conflicts=%d time=%.3fs\n", conflicts, dt);
                printf("v");
                for (int i = 1; i <= nvars; i++) printf(" %d", val[i] >= 0 ? i : -i);
                printf(" 0\n");
                if (proof_fp) fclose(proof_fp);
                return 10;
            }
            trail_lim[dlevel++] = trail_len;
            int lit = (phase[v] != 0) ? (phase[v] > 0 ? v : -v) : -v;
            enqueue(lit, -1);
        }
    }
}
