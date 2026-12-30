# C6.H2.H1 · R7 y R21

El original y ambos donantes siguen abiertos. La cola archivada de bancos compartidos terminó. La [auditoría de los 41 conjuntos](https://github.com/patriciomvera/snake_box/actions/runs/52702993185/job/163106648816) exigió igualdad con el plan, veredicto aceptado, guard, axiomas admitidos, hashes de fuente, orden de ancestros y recorrido recursivo desde cada raíz.

| Donante | Paquete íntegro confirmado en p032–255 | Cohortes con pendientes | Objetivos abiertos | Segundos acumulados del checker nuevo |
|---|---|---:|---:|---:|
| R7 | p248–255 | 30 | 111 | 50 390,07 |
| R21 | p248–255 | 32 | 123 | 67 434,90 |

Los 234 objetivos restantes son mapas finales H3.R1.H1–H4. [EXACT-REMAINING.json](EXACT-REMAINING.json) contiene cada identificador, los rangos disjuntos y las métricas por job. El recorrido acepta como frontera los sellos previos p000–031. Se revisaron los puentes físicos y los ancestros de conexión sin volver a ejecutar los objetivos aceptados.

## Evidencia

- [WARM-SETS.json](WARM-SETS.json) fija las 1.228 fuentes nuevas. [warm-receipts](warm-receipts/) conserva los archivos de veredicto, lint, linaje, hashes y métricas en gzip y base64. [VERDICT-INDEX.json](VERDICT-INDEX.json) identifica los 934 recibos anteriores. Los dos ancestros históricos adicionales de R21 están en [R21-PRIOR.json](R21-PRIOR.json).
- El [piloto R21 p248](https://github.com/patriciomvera/snake_box/actions/runs/52667581055/job/162990750030) duró 69 min 42 s con preparación. Las 36 verificaciones acumularon 3.668,89 s.
- En total se midieron 117.824,97 s de checker en paralelo y un máximo RSS de 14.183.304 KiB. El RSS de procesos incluye páginas compartidas y difiere del consumo del cgroup. El límite de los nuevos runners fue 12 GiB por scope, sin swap.
- Se utilizó Lean 4.33.1. El paquete de soporte archivado corresponde a 802f9f5af5322212e4719d7f482b750c29cf6ea6. Los bytes de check.sh, lint.py, oma_guard.lean, oma_stage.lean y oma_audit.lean coincidieron con la revisión consultada 16fae48138377cb870bc136089ca005de20cf342. El recibo histórico 89fa sigue siendo local.
- En [R21 p160 y p164](https://github.com/patriciomvera/snake_box/actions/runs/52592767353) el primer mapa de cada grupo agotó los 30 minutos. Los cuatro hijos de cada grupo permanecen abiertos. No se repitieron esos fallos. El [objetivo 115](https://github.com/patriciomvera/snake_box/actions/runs/52687610194) se recuperó tras confirmar que la cancelación anterior no dejó veredicto.
- La ejecución integral anterior de p056 y la variante incremental v7 se detuvieron por el guard. Los dos archivos de diagnóstico se conservan separados de las aceptaciones.

## Reproducción de la auditoría

Desde esta carpeta, ejecutar `python3 -I verify-complete-queue.py salida.json` con acceso a las referencias públicas inmutables. El script comprueba los recibos y reconstruye la frontera sin ejecutar Lean ni SAT. El [resultado de referencia](EXACT-REMAINING.json) coincide con el JSON emitido por el job de auditoría. Los manifiestos históricos FRONTIER.json y VERDICT-INDEX.json corresponden al estado previo a la cola nueva.
