# G7 D6 · transporte compartido de entradas

C6.H1.H1 permanece abierto. Este ensayo usó únicamente Actions gratuito. No añade veredictos a FRONTIER-187. La cola 183 de G11 sigue congelada.

## Resultado

En una secuencia que compile la tabla una sola vez, el tiempo estimado de las dos pruebas baja de 920,442 a 754,276 s (18,1 %). Con dos compilaciones separadas se midieron 1.056,584 s sumadas. La reducción de tiempo requiere conservar el módulo del padre.

| Medida en Lean 4.33.1 | G7 D6 LLL | G7 D6 LLR |
|---|---:|---:|
| Intervalo | [17704,19232) | [19232,20502) |
| Operaciones de archivo | 44.988 | 27.837 |
| Entradas compartidas / total | 1.979 / 1.979 | 1.153 / 1.935 |
| Entradas directas (s) | 368,894 | 284,415 |
| Entradas con tabla disponible (s) | 38,094 | 153,358 |
| Tabla compilada en ese ensayo (s) | 312,070 | 302,308 |
| Integral reducida con tabla fría (s) | 475,873 | 580,711 |
| Integral menos compilación de tabla (s) | 163,803 | 278,403 |

La tabla cubre claves de la primera prueba. Cada uno de los 31 teoremas del padre certifica mediante decide +kernel una página de índices y códigos. El hijo prueba por inducción la igualdad con mkLits. Para cada referencia compartida comprueba el límite de la entrada, la igualdad del índice y el código, y la conservación del prefijo al añadir nuevos bancos. En las 782 entradas restantes de LLR comprueba directamente la máscara. Los dos ensayos llegaron a endToEnd con propext, Classical.choice y Quot.sound. El mayor pico de un módulo fue 3.926.096 KiB. No estima la RAM de un proceso oficial con Mathlib y todos sus ancestros.

## Qué se midió y qué se infiere

* [192](https://github.com/patriciomvera/snake_box/actions/runs/53250886528) midió 510,982 s directos en LLL. [198](https://github.com/patriciomvera/snake_box/actions/runs/53252205245) midió 475,873 s con la tabla, un 6,9 % menos. Parte de la diferencia corresponde a variación de otras fases entre máquinas.
* [199](https://github.com/patriciomvera/snake_box/actions/runs/53252574142) completó la prueba reducida mixta LLR y registró axiomas antes de fallar el control directo separado. Ese control incluía opciones de la declaración siguiente. [201](https://github.com/patriciomvera/snake_box/actions/runs/53254231068) compiló solo la referencia directa corregida y sus prerrequisitos. No se repitió la reproducción. El tramo de entradas mixto suma tablas locales 0,606 s, comparación 115,335 s, enlace 33,467 s y semillas 3,950 s. Ahorra 46,1 % contra el control directo.
* La estimación directa LLR sustituye únicamente las entradas en la medición mixta, 580,711 − 302,308 − 153,358 + 284,415 = 409,460 s. El total secuencial compartido conserva la primera compilación y elimina la segunda. Solo en entradas y tabla, 653,309 s directos frente a 503,522 s compartidos. Se excluyen instalación, proyección de testigos e importaciones oficiales. No se midió una cola oficial caliente. 
* Si dos máquinas pueden trabajar en paralelo desde cero, con un padre compartido que bloquea a ambos hijos, el camino crítico ilustrativo sería 312,070 + 278,403 = 590,473 s frente a 510,982 s directos. Con el padre ya disponible serían 278,403 s. Conviene agrupar hermanos en un trabajador con módulos autenticados y evitar recompilar la tabla por hijo. La decisión de ampliar depende de medir el padre real y sus dos hijos en una misma sesión oficial.

## Fuentes y alcance

[Auditoría de reconstrucción](https://github.com/patriciomvera/snake_box/actions/runs/53252724441). Ejecutar `python3 -I verify200.py salida-nueva` desde este directorio para materializar 15 fuentes. G7-D6-200.json fija intervalos, orden, SHA, tamaño y ancestros. Los ocho programas mantienen byte a byte desde seedBridge hasta OMA.solution y el prefijo anterior al transporte. El padre conserva la reducción original, con teoremas adicionales. Los otros seis nodos internos conservan sus fuentes. Las 15 entradas pasaron el control estático en 199. El conjunto 200 sustituiría a 190 y 198 en G7 D6, nunca debe coexistir con ellos como trabajo disjunto.

share202.py corrige el corte del control directo de share199.py. Se ensayaron sus partes por separado. Las pruebas reducidas sustituyen hechos ajenos a las igualdades de los testigos y excluyen OMA.solution. No se ejecutó la entrada oficial completa ni se verificaron en Lean las otras seis pruebas. MEASUREMENTS-202.json contiene los extractos con las marcas de tiempo, los picos y los cálculos. No se ha modificado ningún certificado aceptado.
