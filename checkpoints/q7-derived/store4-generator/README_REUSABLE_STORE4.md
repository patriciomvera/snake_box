# Generador Store4 Reutilizable (Lean 4.33.1 / OMA checker 26b4f6bc)

Paquete autónomo, sin credenciales ni tokens, con la versión exacta y corregida que obtuvo veredicto `accepted` en `vseven_delivery21433121` (publicado en `patriciomvera/snake_box@6a12bf76949e01377e41ac9e31d4af786d3a23e6`).

## Contenido
- `build_vseven_21433121_store4.py`: generador corregido que transforma cualquier hoja `Replay.Compact` (árbol `Store` binario + `unpack`) en un archivo autónomo `Store4` (árbol 4-ario, reuso de slots, pasos bit a bit sin `unpack`/`Nat.pow`/`Nat.log2`, `evenMask` en bloques de 64 bits con `||| (evenMask n <<< 128)`, sin `set_option exponentiation.threshold`, sin `local abbrev`, sin `native_decide`, solo `[propext, Classical.choice, Quot.sound]`).
- `ReplayCommon.lean`: núcleo de definiciones y lemas de corrección de `ReplayFast` (`Store4`, `evenMask`, `res`, `runProg`) reutilizable como referencia para C4 / C5 / C6 / C7.
- `run_local_21433121.py`: runner 100 % offline del checker oficial `26b4f6bc` contra un clon local ya verificado (`oma-objects.txt`, 15/15 objetos), sin `git fetch`.
- `RECIPE_21433121.txt`: receta exacta de verificación usada en la corrida `accepted` (63,89 s checker oficial, 53,56 s Lean).
- `checker_26b4f6bc.sha256`: hashes SHA-256 de `tools/check.sh` y `tools/lint.py` fijados a `26b4f6bc54ca49aa93a9f51111849daac01d9519`.

## Entradas mínimas para reutilizar en C4 / C6 / C7
1. Una hoja Lean existente en formato `Replay.Compact` (con `def s0 : Store := ...`, `theorem ok0..okN` y `theorem last`) o un par `(cláusulas iniciales, secuencia de resoluciones binarias/LRAT)`.
2. Un checkout compilado de `formal-conjectures @ 9097e2f9` con Lean 4.33.1 (`819816b2`) y un clon local del checker `26b4f6bc`.
3. Ajustar en `build_vseven_21433121_store4.py` las rutas de entrada/salida y el parámetro `evenMask N` según el ancho de variables (`N = ceil(max_lit_bit / 128)`), y correr `run_local_21433121.py` apuntando al archivo generado.

## Advertencia de memoria
En `vseven_delivery21433121` (4.941 resoluciones, 1.317 puts, `depth=6`, 280.437 B), `lean` completó en 53,56 s; el pico medido sobre suma del árbol de procesos fue 9.877,6 MiB (puede sobrecontar páginas compartidas, pero conviene mantener bloques moderados en CI de 12 GiB).
