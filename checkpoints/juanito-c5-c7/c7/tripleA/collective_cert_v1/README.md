# Formato Colectivo TripleA — Fuentes Completas Ejecutables v1 (PROPOSED — NOT RUN)

> **ESTADO: FUENTE PROPUESTA — NO EJECUTADA — NO ACEPTADA (`PROPOSED — NOT RUN — NOT ACCEPTED`).**
> **CANDIDATO:** `leaf[258]` — **CANDIDATE — pending ID coordination with c6_triangle/Kai, not reserved.**
> Cero `sorry`, cero placeholders, cero `native_decide`. No se ejecutó Lean ni el checker oficial (`26b4f6bc`) sobre objetivos reales; validado únicamente mediante replay independiente en Python puro + `tools/lint.py --code` estático.
> Referencia anterior (sin reemplazar ni borrar): `collective_cert_proposal_v0/` (commit `c762c606`).

---

## 1. Estructura elegida y justificación

- Al auditar los 40 padres existentes en TripleA con todas sus hojas sin aceptar, **ninguno** baja de `60.295` pasos acumulados (el menor es `idxs=[36, 37]`), por lo que forzar un padre monolítico sin partir excedería el tope conservador de 30.000 pasos y arriesgaría OOM (como ocurrió en Prototipo B a 57.368 pasos y en `leaf[258]` a 53.110 pasos).
- Elegimos como candidato **fallido/inactivo/disjunto** a `leaf[258]` (`...R1.H4.R1.H4.R1.H2.R1.H3.R1.H2`): hizo OOM local en 15 GiB (53.110 pasos, 484.104 B), `shard_15` ya corrió en `triplea-free-receiver` (`ba7d9a4d`, 7 aceptadas) sin aceptarlo, y no está en `oom-static/manifest.json`. Sus vecinos `256, 257, 259` ya están aceptados localmente (`841178034`).
- **Estructura:** una reducción genuina nueva de 3 premisas (`leaf[258].R1.lean`, 5.172 B, corte determinista en variables físicas `v29` y `v78` desde `res.txt`, cero búsqueda SAT, solo `H1..H3` + `theorem main`, cero `Store4`/`Prog`) + **una prueba terminal colectiva única** para `H1` (patrón Prototipo B / C5) + dos hojas compactas seguras (`H2`, `H3`) para cerrar `leaf[258]` completo dentro del presupuesto de 30.000 pasos.

## 2. Compatibilidad con el emisor colectivo genérico de C5 (`9adaa95b`)

Verificamos `collective-dag-store4.mjs` (`9adaa95b`, con recibo oficial ACCEPTED en C5 `ea04d5a5`: 12 GiB, 243,73 s total / 86,50 s Lean, 25.135 pasos únicos, 7 máscaras finales). **No es reutilizable sin adaptación** porque difiere la firma física y el empaquetado:

| Parámetro | Emisor C5 (`9adaa95b`) | TripleA / Prototipo B (`bfee823e`) |
|---|---|---|
| Máscara de resolución | `evenMask 8` (1024 bits, 512 vars) | `evenMask 13` (1664 bits, 832 vars) |
| Codificación de raíces | `(leaf <dec>)`, 40 dígitos base 8192 (13 bits) | `(leaf 0x<hex>)`, `Replay.readBits 16` (11 bits, <2048) |
| Tokens / palabras | 17 bits (slot < 32.768), palabras de 68 bits | **15 bits (slot < 8.192), palabras de 60 bits** |
| Puente físico | Axiomas C5/Sinz | `Wedge + CertH7 + Q7.OrbitH7.Physical` + fix seguro de `layer` (`s=1`) |

Sí reutilizamos íntegra la arquitectura de verificación formal: `ReplayFast.runProg_sound` → `Good4 f done.1` → `outputs_ok (by rfl)` → `collect : ∀ m ∈ [...], Replay.Sat f m` → proyección exacta por `List.Mem` (`by decide`) en `collectiveBranch1/2` → cierre único `OMA.solution`.

## 3. Presupuesto y resultados de validación en Python puro (`validation_log.json`)

| Archivo | Tipo | Bytes (≤500 KB / 512 KiB) | Bases | Pasos vivos (≤30.000) | `max_slot` (<8.192) | `lint.py --code` | Replay exacto |
|---|---|---:|---:|---:|---:|---|---|
| `reductions/...R1.H2.R1.lean` | Reducción 3 premisas | 5.172 B | — | — | — | **OK** | N/A |
| `proofs/...R1.H2.R1.H1.lean` | **Colectiva terminal (2 ramas, v91)** | **342.341 B** | **1.813** (vs. 2.918, −37,9 %) | **25.575** (vs. 28.839, −11,3 %) | **2.933** (`depth=6`) | **OK** | **2/2 slots exactos (1863, 2544)** |
| `proofs/...R1.H2.R1.H2.lean` | Hoja compacta segura | **328.827 B** | 1.770 | **26.847** | **2.852** (`depth=6`) | **OK** | **Exacto** |
| `proofs/...R1.H2.R1.H3.lean` | Hoja compacta segura | **316.747 B** | 1.758 | **23.425** | **2.950** (`depth=6`) | **OK** | **Exacto** |

- Guardia de roundtrip 15-bit: **OK** en los 3 archivos de prueba.
- Memoria pico de replay Python: `257,8–268,4 KiB` (`21.116 KiB` RSS total del proceso validador).

## 4. Pendiente de coordinación con `c6_triangle`/Kai
- Confirmar que `leaf[258]` (`tripa_0258`, `shard_15`) queda libre/inactivo antes de cualquier reserva o ejecución del checker oficial.
- Autorización explícita para correr el checker oficial (`26b4f6bc`) sobre `R1` + `H1/H2/H3` (en 12–16 GiB RAM).
