# C6.H1.H1 · preparación sin gasto de G7 y G11

FRONTIER-187 sigue vigente. Se conservan los sellos G9/G25/G33 y quedan abiertos los dos vínculos R7/R21. No hay nuevos veredictos oficiales. No se ha despachado ningún trabajo HF ni se autoriza un lote con este documento.

## Cobertura y archivos

CHRONO-PLAN-190.json fija las 12 raíces disjuntas, 12.570.913 operaciones archivadas de G7 y 11.508.042 de G11. Intervalos semiabiertos en el índice de cada archivo. La auditoría [53250968646](https://github.com/patriciomvera/snake_box/actions/runs/53250968646) cotejó DAG-148, FRONTIER-187, la cola congelada 183 y las fuentes G7 D6. La descomposición base da 1.581 pruebas y 1.569 reducciones binarias candidatas. Ninguna se acredita como avance.

| Raíz | Intervalo | Operaciones | Máx. prueba B | Máx. reducción B | Peso de pruebas h |
|---|---|---:|---:|---:|---:|
| G7 D1 | [290128, 570135) | 6386419 | 288152 | 235234 | 104.52 |
| G7 D2 | [147778, 290128) | 3188517 | 510213 | 80844 | 46.75 |
| G7 D3 | [77005, 147778) | 1595073 | 464611 | 58485 | 17.24 |
| G7 D4 | [44040, 77005) | 802382 | 477912 | 20264 | 7.78 |
| G7 D5 | [28302, 44040) | 402675 | 560651 | 15576 | 3.06 |
| G7 D6 | [17704, 28302) | 195847 | 475272 | 24340 | 1.85 |
| G11 D1 | [266145, 525812) | 5842664 | 303825 | 273239 | 97.91 |
| G11 D2 | [138718, 266145) | 2926124 | 444921 | 54353 | 37.00 |
| G11 D3 | [72896, 138718) | 1458853 | 434382 | 48184 | 16.32 |
| G11 D4 | [43372, 72896) | 736223 | 446976 | 26762 | 7.17 |
| G11 D5 | [25475, 43372) | 361829 | 558685 | 24526 | 3.11 |
| G11 D6 | [17261, 25475) | 182349 | 1463393 | 13052 | 0.95 |

* Ejecutar `python3 -I verify193.py --claims` en el directorio de este informe para imprimir el nombre, los SHA ordenados, el SHA de la fuente, el tamaño y la fila de cada candidato. Los registros plan y proofs son JSON comprimido con gzip en base64. Cada ruta L/R añade H1/H2 de su reducción R1. La fila guarda inicio, fin, operaciones, referencias externas, salidas, peso, SHA de los índices de entrada y salida (uint32 little endian). Los nodos internos añaden corte, SHA, bytes, cruces y tramos. Las hojas enlazan el SHA, tamaño y SHA de las cadenas. G11 D6 toma sus fuentes únicamente de 183.
* En el entorno privado original con Python 3.12, desde el directorio de los insumos de confianza, ejecutar `python3 -I /ruta/build193.py G7 6`. Un cuarto argumento de salida opcional crea un directorio nuevo con las fuentes por SHA. Mantener privados los archivos de entrada y las cachés. El generador comprueba los identificadores leídos, los pivotes, los resultados intermedios, el contenido de las salidas y los acarreos. La partición añade al hijo derecho exactamente las referencias producidas por el izquierdo que el izquierdo debe transmitir. Se verifican la unión y el orden. La compilación Lean sigue siendo necesaria.
* La cola G7 D6 está en G7-D6-V17-L.json y G7-D6-V17-R.json. [53250674981](https://github.com/patriciomvera/snake_box/actions/runs/53250674981) pasó las 15 verificaciones estáticas con warm.py prepare. El ensayo 191 se detuvo por una aserción de instrumentación que suponía una sola página de salida. [192](https://github.com/patriciomvera/snake_box/actions/runs/53250886528) corrigió el conteo a cuatro sin cambiar la prueba. En G7 D6 LLL [17704,19232), con 44.988 operaciones, 1.979 semillas y 204 salidas, la proyección de testigos tomó 1,99 s. El ensayo reducido hasta endToEnd tomó otros 510,982 s, con 368,894 s en entradas, 82,331 s en reproducción y 52,929 s en salidas. El pico por módulo fue 3.734.344 KiB. Solo se observaron propext, Classical.choice y Quot.sound. Los tiempos incluyen carga, elaboración, kernel y escritura. La división en módulos, los testigos proyectados y la omisión de OMA.solution impiden tratarlo como veredicto del checker.
* G11 D6 queda reservado exclusivamente a [183](https://github.com/patriciomvera/snake_box/blob/8762e6726f3e1cf2afbde806e17f7df4f21e08f5/checkpoints/q7-derived/c6-h1-h1-exact/G11-D6-SPLIT-183-SPEC.json), corte 21561, cola SHA-256 0a5175285cf676651dba374b56cd4019abf75c7d06f27af48c5a10e6c7ec2e55. No despachar sin resolver la denegación. Verificar antes que no exista una ejecución o recibo posterior.

## Referencias compartidas

El ensayo reducido 188 conservó los cuerpos de los testigos de los ancestros por SHA. Extraer la igualdad del testigo redujo el lector de 614.307 a 122.499 bytes en G7 y de 519.749 a 92.608 en G11. El tiempo de evaluación numérica se mantuvo alrededor de 33–35 s por donante.

En D1 y D2, access194.py cuenta 2.091.796 lecturas heredadas de 70.876 identificadores sumados por raíz. Hay otras 774.767 lecturas de resultados internos. Reutilizar una página probada permite comparar índices y códigos compactos en vez de expandir cada máscara. En [195](https://github.com/patriciomvera/snake_box/actions/runs/53251347453), con el banco proyectado y solo teoremas nuevos en el módulo compartido, las dos páginas de 64 entradas y una de 32 salidas por donante costaron 37,421 s en G7 y 38,285 s en G11. Transportarlas bajo permutación costó 0,845 s y 1,033 s. Los teoremas resultantes usan propext y Classical.choice. Es un ensayo reducido en Lean 4.33.1. Se reemplazaron los hechos ajenos al testigo, se omitió la entrada OMA y no se midió la reproducción completa en esos tiempos.

OPTION-196.json contiene cuatro posibles reemplazos de las reducciones base D1/D2. Cada uno añade únicamente 16 teoremas de 64 referencias de alto uso. [53251628646](https://github.com/patriciomvera/snake_box/actions/runs/53251628646) verificó estáticamente los cuatro y recuperó byte a byte el origen al retirar esos teoremas. Los 4.096 índices cubrirían 622.665 lecturas, el 29,8 % de las heredadas de esas raíces. Falta integrar la ruta selectiva en el lector de un hijo real. Conservar el orden de las semillas, comprobar índices y códigos compactos ante cada página y usar el lector original para las restantes. Repinar todos los descendientes del padre elegido antes del control oficial. No mezclar ni programar ambas variantes del mismo objetivo.

## Presupuesto y límites

MEASUREMENTS-197.json contiene las filas, perfiles, hipótesis y extractos de los registros. Los pesos limitan cada candidato nuevo a 1.150 s estimados, 2.850 semillas, 1.150 salidas, 79.000 operaciones y 12.000 posiciones. G11 D6 preexistente se mantiene sin modificar. La referencia oficial 180 midió 25,22 s de reducción y 1.065,28 y 1.548,54 s para los dos hijos. Cuatro compilaciones de importaciones sumaron 778,12 s por separado. Pico de cgroup 23,06 GB, con otras referencias de hasta 30,14 GB. Usar como máximo una comprobación simultánea por trabajador de 32 GB y conservar los límites oficiales, el registro de memoria y el margen de tiempo para cada llamada.

En el plan base, el peso de las pruebas suma 343,67 horas de trabajador. Variar ese peso entre 0,675 y 1,20 y añadir una reducción de referencia por nodo e importaciones parciales por grupo de hasta ocho arroja 287–467 horas de trabajador, US$8,61–14,02 a la tarifa histórica. Esto excluye descargas, importaciones adicionales, esperas, fallos y sobrecostes de los padres grandes. No es cota, plazo, presupuesto autorizado ni recomendación de lanzamiento masivo. El camino corto es medir primero la ruta compartida en un hijo real, comprobar la reducción y ambos hijos, reutilizar únicamente módulos autenticados por linaje y recalibrar antes de escalar.
