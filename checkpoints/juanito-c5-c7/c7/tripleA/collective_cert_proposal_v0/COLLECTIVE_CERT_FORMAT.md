# Formato Colectivo de Certificados para Bloques Futuros de TripleA (Propuesta v0)

> **ESTADO: FUENTE PROPUESTA — NO ACEPTADA (`PROPOSED — NOT ACCEPTED`).**
> Ningún archivo de esta carpeta ha sido ejecutado ni aceptado por el checker oficial (`26b4f6bc`) sobre objetivos reales.
> No modifica ancestros ya aceptados, no toca las 225 hojas externas de Kai ni los 15 recibos ya verificados en `checkpoints/q7-derived/triplea-free-receiver/receipts/`, y no cubre U60 ni TripleB.

---

## 1. Objetivo

Aplicar el principio solicitado por Patricio M. Vera a **bloques futuros** de TripleA (y, por extensión, futuras ramas de C7 con estructura análoga):

1. **Demostrar una sola vez en Lean** la validez de una colección compartida de cláusulas o implicaciones (`entailments`) dentro de un **ancestro o reducción genuina**.
2. Que **cada objetivo individual** obtenga su cláusula exacta por **pertenencia/proyección formalmente verificada** (`List.Mem` cerrado con `by decide` en el kernel, o `List.get` con prueba de rango) — nunca por hash sin prueba ni importando hermanos arbitrarios.
3. Mantener intacto el checker oficial `26b4f6bc`, Lean `v4.33.1`, límite de archivo `≤ 524.288 B` (objetivo `≤ 500.000 B`), axiomas permitidos `{propext, Classical.choice, Quot.sound}`, sin `native_decide`, y sin modificar ancestros ya aceptados.

---

## 2. Medición real del grado de compartición en TripleA

Antes de diseñar, medimos los **264 certificados existentes** de TripleA (`258` hojas sin partir + `6` sub-hojas partidas de `leaf[119]` y `leaf[208]`, a partir de `tripleA_work/res.txt` con `2.873.645` nodos = `4.433` bases + `2.869.212` pasos de resolución, `tripleA_compact_manifest.json` y `/tmp/tripleA_leaves/`). Todos los números siguientes son medidos directamente sobre los archivos reales:

### 2.1 Desglose global de los 264 archivos actuales

| Componente | Bytes totales (264 hojas) | % del total | Observación |
|---|---:|---:|---|
| Preámbulo repetido (`tripleA_preamble.lean`, 60.456 B × 264) | 15.960.384 B | 19,7 % | 100 % idéntico en cada hoja |
| Pruebas de cláusulas físicas base (`s0 + link`) | 26.655.653 B | 32,9 % | **383.908** instancias vs. solo **4.411** cláusulas físicas distintas (**87,03×**) |
| Programa `ReplayFast` (`pr + ok`) | 35.151.443 B | 43,3 % | **7.179.778** pasos vivos acumulados |
| `OMA.solution + peel_all` | 1.722.812 B | 2,1 % | ~6,5 KB por hoja (la mayor parte es el puente repetido `restore27 → Physical`) |
| **Total 264 hojas** | **81.127.378 B (81,13 MB)** | **100 %** | Promedio: 307,3 KB/hoja; `241` máscaras `target_val` distintas |

### 2.2 Compartición jerárquica de cláusulas físicas base (258 hojas sin partir)

| Nivel de agrupación | Grupos con ≥2 hojas | Hojas cubiertas | Instancias base | Bases distintas | Duplicación | Ahorro en pruebas base |
|---|---:|---:|---:|---:|---:|---:|
| Padre inmediato (`R1`) | 104 | 238 | 352.383 | 208.152 | **1,69×** | 40,9 % |
| Abuelo (2 niveles) | 76 | 254 | 373.042 | 171.587 | **2,17×** | 54,0 % |
| Bisabuelo (3 niveles) | 47 | 258 | 376.601 | 119.949 | **3,14×** | 68,1 % |
| Raíz TripleA (global, 264 hojas) | 1 | 264 | 383.908 | 4.411 | **87,03×** | 98,9 % |

### 2.3 Medición exacta de unión de pasos DAG en dos bloques sin solapamiento con Kai

| Bloque (0 solapamiento con las 225 de Kai) | Hojas | Bases (suma → unión) | Pasos DAG (suma → unión) | Bytes actuales (suma) | ¿Cabe en 1 archivo y 16 GiB? |
|---|---:|---|---:|---:|---|
| `R1.H4.R1.H2` (`247, 248, 249`) | 3 | 3.264 → **2.116** (**1,54×**, −35,2 %) | 33.282 → **31.085** (**1,07×**, −6,6 %) | 604.537 B | **Sí** (~358,6 KB est., `depth=6`, `max_slot=3.262`) |
| `R1.H4.R1.H4` (`256, 257, 259`) | 3 | 4.924 → **2.398** (**2,05×**, −51,3 %) | 57.434 → **51.332** (**1,12×**, −10,6 %) | 845.605 B | **No recomendado en 16 GiB** (51k pasos cerca del OOM observado en `leaf[258]` a 53k pasos) |

**Hallazgo técnico honesto:** mientras las **cláusulas físicas base** se repiten masivamente (1,54×–87,03×) y el **preámbulo** se repite 100 %, los **pasos de resolución** de hojas hermanas en `res.txt` solo comparten un **~7–12 %** porque restringir por `v = true` vs. `v = false` recorre sub-ramas mayormente disjuntas del DAG. Por eso, el empaquetado colectivo debe ser **consciente del presupuesto de pasos y memoria** (ver §4 y §5).

---

## 3. Forma en Lean: diseño de dos niveles sin `def`/`Store4`/`Prog` top-level

### 3.1 Restricción exacta del checker oficial `26b4f6bc` (`tools/lint.py`)

Al auditar `tools/lint.py` (línea 1277), el checker oficial impone sobre toda reducción `reductions/<X>.R<n>.lean`:
- Primer import obligatorio: `import OMAReductions.<parent_mod>`; siguientes imports: solo `import Mathlib...`.
- Declarar entre **2 y 4** hipótesis genuinas `def H1 : Prop := ...` .. `def Hk : Prop := ...`.
- **Prohibido** declarar cualquier otro `def`, `abbrev`, `structure`, `inductive`, `class` o `instance` a nivel superior (`only the H definitions may be declared (lemmas are fine)`).
- **Permitido:** declarar `theorem` y `lemma` a nivel superior, que quedan disponibles transitivamente para todas las hojas descendientes que importen la reducción padre.

### 3.2 Nivel 1 (preferido cuando el bloque cabe en presupuesto): Colección de implicaciones derivadas (`coll_entails_valid`)

Cada cláusula objetivo `target_val` de una hoja TripleA es una máscara de bits sobre las 128 variables físicas de ocupación de celda (`v = s*64 + x + 1`, `b = 2*v` literal positivo, `b = 2*v+1` literal negativo), y es **incondicionalmente implicada** por las hipótesis físicas raíz sobre `z : Fin 52 → Bool × Fin 64` (antes de aplicar las hipótesis de corte `j0..jk` de la hoja).

Por tanto, el teorema colectivo en una **nueva reducción ancestro** tiene una firma **100 % pura en `Mathlib`/Core** (cero `def`, cero `Store4`, cero `Prog`, cero `Wedge` en el tipo):

```lean
theorem coll_entails_valid
    (z : Fin 52 → Bool × Fin 64)
    (inj : Function.Injective z) (adj : ...) (ends : ...)
    (l : List Nat) (holes : ...) (seen : ...) (dbl : ...) :
    ∀ c ∈ ([0x<tval_0>, 0x<tval_1>, ..., 0x<tval_{m-1}>] : List Nat),
      ∃ b < 258, c.testBit b = true ∧
        (if b % 2 = 0 then
          (∃ i : Fin 52, (z i).2.val = ((b / 2) - 1) % 64 ∧ ((z i).1 == (z 0).1) = (((b / 2) - 1) / 64 == 0))
        else
          ¬ (∃ i : Fin 52, (z i).2.val = ((b / 2) - 1) % 64 ∧ ((z i).1 == (z 0).1) = (((b / 2) - 1) / 64 == 0)))
```

**Proyección en cada hoja individual (`proofs/<target>.lean`, ~1,5–2,5 KB):**

```lean
import OMAReductions.<parent_mod>
import Mathlib

theorem OMA.solution : OMA.<parent_mod>.<parent_field> := by
  intro z inj adj ends l holes seen dbl j0 ... jk
  obtain ⟨b, hb, htb, hsat⟩ :=
    OMA.<ancestor_mod>.coll_entails_valid z inj adj ends l holes seen dbl 0x<tval_i> (by decide)
  have hbits : ∀ k < 258, Nat.testBit 0x<tval_i> k = true → k = b0 ∨ ... ∨ k = br := by decide
  rcases hbits b hb htb with rfl | ... | rfl
  · ... -- contradicción directa con j_m
```

Alternativa equivalente por índice si `L` fuera grande: usar `L.get ⟨idx, by decide⟩` en lugar de `List.Mem` para acceso `O(idx)` sin expandir disyunciones de `List.mem_cons`.

### 3.3 Nivel 2 (cuando el bloque excede el tope de pasos/RAM): Colección de cláusulas físicas base (`coll_base_valid`)

Si un bloque futuro tiene hojas pesadas cuya unión supera ~30.000 pasos (como `R1.H4.R1.H4` con 51.332 pasos unión), el ancestro demuestra una sola vez `coll_base_valid : ∀ c ∈ L_base, Sat z c` para las cláusulas físicas base compartidas (p. ej. 2.100–2.400 cláusulas, 0 pasos de resolución, <220 KB). Cada hoja pesada proyecta sus cláusulas base desde `coll_base_valid` y ejecuta solo su propio `ReplayFast` reducido, ahorrando ~35–52 % de bytes y todas las pruebas repetidas por `decide`.

---

## 4. Empaquetado y decodificación de `L` y del programa de unión

1. **Lista de cláusulas derivadas `L_ent`:** `List Nat` deduplicada con las máscaras hexadecimales exactas (`≤ 258` bits por cláusula, típicamente `2–12` literales). Sin compresión opaca ni hashes: el kernel verifica pertenencia exacta por `by decide` (`List.Mem`).
2. **Cláusulas físicas base:** codificación de `readBits 16` (11 bits por índice de bit activo, hasta 16 literales por cláusula, idéntica a `emit_tripleA_leaf.py`).
3. **Programa multi-salida de unión (`compile_union_multi_target_prog`):**
   - Canonicaliza cada paso restringido por firma `(rmask, key_a, key_b)` (con claves enteras `O(1)`) para garantizar 100 % de corrección cuando distintas hojas restringen el mismo nodo de `res.txt` a máscaras diferentes.
   - Fija (`pin`) los slots de las raíces objetivo `r_0, ..., r_{m-1}` para que el recolector de slots libres no los sobrescriba.
   - Al terminar el único recorrido `runProg`, verifica en una sola igualdad `by rfl`: `(get4 stFinal out_0, ..., get4 stFinal out_{m-1}) = (0x<tval_0>, ..., 0x<tval_{m-1}>)`.
   - Aplica la **guardia fail-closed de tokens de 15 bits**: todo token `0 ≤ t < 32.768`, todo índice de slot `< 8.192`, empaquetado en palabras de 60 bits (4 tokens/palabra) con verificación exacta de ida y vuelta (`roundtrip`).
4. **Almacén 4-ario sin `inductive Store4` top-level (para el cuerpo de prueba en reducciones):**
   - Dado que `lint.py` prohíbe `inductive` y `def` top-level en reducciones, el cuerpo de `theorem coll_entails_valid` construye las operaciones del almacén 4-ario mediante `let` locales sobre tuplas anidadas `Prod` de Core (`T 0 := Nat`, `T (d+1) := (T d × T d) × (T d × T d)`) y funciones `let rec` puras. Así se preserva acceso `O(log_4 N)` en el kernel sin declarar ningún tipo ni definición top-level.

---

## 5. Modelo de costo esperado (con números medidos en `R1.H4.R1.H2`)

Para el bloque de demostración `R1.H4.R1.H2` (`leaf[247], leaf[248], leaf[249]`, 0 solapamiento con Kai):

| Métrica | 3 hojas actuales (standalone) | Formato colectivo propuesto (Nivel 1) | Cambio |
|---|---:|---:|---:|
| Archivos pesados (>60 KB) | 3 | **1** (colección ancestro) | −66,7 % |
| Archivos de hoja (`247 / 248 / 249`) | 220.063 / 65.706 / 318.768 B | **2.054 / 1.555 / 2.438 B** | **−99,0 %** |
| Bytes totales del bloque | 604.537 B | **~364.643 B** (est. 358.596 B col. + 6.047 B proy.) | **−39,7 %** |
| Pruebas de cláusulas base | 3.264 | **2.116** | **−35,2 %** |
| Pasos de resolución vivos | 33.282 | **31.085** | **−6,6 %** |
| `max_slot` / profundidad / palabras | — | `3.262 ≤ 8.192` / `depth=6` / `10.052` words | Guardia 15-bit OK |
| Elaboraciones Lean pesadas (10–14,5 GiB) | 2–3 | **1** (+ 3 hojas triviales <1 GiB) | −50 % a −66 % |

**Regla de empaquetado (bin-packing) recomendada para runners de 16 GiB:**
- Tope duro por colección Nivel 1: `union_live_steps ≤ 30.000` (conservador frente al OOM medido a 53.110 pasos en 15 GiB), `max_slot ≤ 8.192`, `bytes ≤ 500.000 B`.
- El mayor beneficio proporcional ocurre en **racimos de hojas pequeñas/medianas** (0 a 10.000 pasos), donde 1 sola colección amortiza 5–15 veces el preámbulo de 60,4 KB y el piso base de ~10,3 GiB de Mathlib+Lean.

---

## 6. Cumplimiento punto por punto con `t356u` y `26b4f6bc`

| Regla | Estado | Detalle exacto |
|---|---|---|
| Cada envío importa solo su reducción padre genuina | **Cumple** | `import OMAReductions.<parent_mod>` + `import Mathlib`. Cero imports de hermanos. Las hojas nietas (`249`) acceden a `coll_entails_valid` por importación transitiva genuina de su linaje. |
| Reducciones con 2–4 premisas genuinas `H1..Hk`, sin `H` dummy | **Cumple** | Se mantienen las 2–4 definiciones reales `H1..Hk` del corte en variables físicas. |
| Sin `def`/`Store4`/`Prog` top-level en reducciones | **Cumple en `lint.py` / requiere visto bueno de Kai en espíritu `t356u`** | Cero `def`/`abbrev`/`structure`/`inductive` top-level fuera de `H1..Hk`. Sin embargo, el cuerpo `by ...` del teorema colectivo sí contiene un verificador `let`-local pesado (~350 KB). Ver §7 (pregunta abierta #1 para Kai). |
| No modificar ancestros ya aceptados | **Cumple** | Solo aplicable a **nuevos** nodos de reducción futuros (por ejemplo, futuras particiones de hojas grandes o nuevas ramas aún no verificadas). |
| No re-verificar linaje aceptado | **Cumple** | No se vuelve a correr ninguna reducción ni hoja aceptada. |
| Sin hash sin prueba; proyección exacta | **Cumple** | Cada hoja proyecta su cláusula literal por `List.Mem` (`by decide`) o `List.get`. |
| Axiomas `{propext, Classical.choice, Quot.sound}`, sin `native_decide`, `≤ 524.288 B` | **Cumple** | Validado en prototipo sintético (`toy/`): solo `[propext, Quot.sound]`. |

---

## 7. Riesgos, preguntas abiertas para Kai y qué falta para aceptación

### Preguntas abiertas para Kai (antes de cualquier corrida real)
1. **Aprobación explícita sobre peso de reducciones (`t356u`):** `tools/lint.py` permite `theorem` arbitrarios en `reductions/*.lean` hasta 512 KiB, pero `t356u` buscaba mantener las reducciones ligeras («already-proved theorem-only helper lemmas»). ¿Aprueba Kai que **nuevas** reducciones futuras lleven `theorem coll_entails_valid` (o `coll_base_valid`) con prueba `let`-local de hasta ~450 KB, o prefiere limitar el colector a Nivel 2 (solo cláusulas base) o a bloques de hojas pequeñas (<10k pasos)?
2. **Rendimiento en kernel del almacén `Prod` `let`-local vs. `inductive Store4`:** El prototipo sintético (`toy/`) validó la firma theorem-only y la proyección `List.Mem` en `0,658 s` / `493 MiB`, pero **no** hemos medido todavía el tiempo/RAM en kernel de un almacén 4-ario basado en `Prod` anidados a escala de 30.000 pasos (no se ejecutó el checker oficial por restricción de alcance). Conviene correr 1 piloto controlado en un nodo futuro nuevo una vez que Kai autorice el formato.
3. **Ubicación del nodo colector en ramas futuras:** En el árbol actual de TripleA las 133 reducciones ya están aceptadas y las 225 hojas pendientes están en el coordinador de Actions de Kai. Por lo tanto, este formato aplica a: (a) **nuevas particiones** si alguna hoja externa pesada (como `leaf[258]`) falla por OOM en Actions y requiere dividirse en un nuevo nodo de reducción, o (b) **próximos bloques/ramas** de C7 que aún no tienen reducciones aceptadas.

### Qué falta para pasar de «fuente propuesta» a «aceptación real»
- [ ] Visto bueno de Kai a las preguntas #1–#3 y asignación de IDs de un bloque futuro sin solapamiento.
- [ ] Completar el emisor con el cuerpo `let`-local completo sobre `Prod` (reemplazando el `sorry` del blueprint `proposed_collection_R1_H4_R1_H2.lean`, que hoy está intencionalmente marcado `PROPOSED BLUEPRINT ONLY`).
- [ ] Ejecutar 1 piloto real en `tools/check.sh` (`26b4f6bc`) midiendo wall-time, peak RSS y auditoría de axiomas antes de escalar.

---

## 8. Evidencia del prototipo sintético (`toy/`)

El archivo `toy/toy_collective_cert.lean` (sintético de 4 variables, **NO** es un ID de TripleA ni una entrega OMA) elaboró limpiamente con Lean `v4.33.1` (`819816b2e0a3`):
- **Salida:** `EXIT=0`, tiempo `0,658 s`, RSS máximo `504.660 KB` (~492,8 MiB).
- **Axiomas (`#print axioms`):** exactamente `[propext, Quot.sound]` para `coll_valid` y los 3 objetivos proyectados `toy_target_H1..H3` (cero `sorryAx`, cero `native_decide`).
