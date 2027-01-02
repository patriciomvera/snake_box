# C6.H1.H1 · Saldo exacto y decisión de ingeniería

[FRONTIER-152](FRONTIER-152.json) y [mediciones](MEASUREMENTS-153.json). Auditoría recursiva [53222502457](https://github.com/patriciomvera/snake_box/actions/runs/53222502457). G7 cerró el subárbol de 11 nodos y G11 el de 9. Cada uno conserva nueve raíces disjuntas de profundidad 1 a 9. G9, G25 y G33 están sellados. Las dos referencias R7/R21 continúan abiertas por linaje. No hay sello de #32.

## Cuánto trabajo se puede eliminar

[DAG-148](DAG-148.json) excluía la ejecución 145 ya aceptada. Las 18 metas coinciden con la frontera final. Ejecutar dag148.py y subsumption153.py con argumento G7 o G11 desde el directorio privado de cadenas. Los programas comprueban los SHA locales antes de leer la caché. Los índices son identificadores de filas reducidas, no números de línea del LRAT. Cada fila concatena una o más resoluciones. Las dos clausuras inversas, desde la contradicción y desde todas las salidas de intervalo, alcanzan las mismas filas residuales.

|Donante|Filas distintas vivas|Resoluciones|Prefijos compartibles en su intervalo|Ahorro al usar la primera máscara idéntica|
|---|---:|---:|---:|---:|
|G7|561932|12741863|145085|676|
|G11|515298|11668545|132412|568|

Cada prueba de ahorro se hizo por separado. El recorrido de subsunción adicional indexa cláusulas de hasta ocho literales, sustituye solo por una cláusula previa más fuerte, reconstruye cada pivote original, elimina pasos innecesarios y verifica inclusión en las salidas. En las cuatro raíces mayores elimina 4204 de 18343724 operaciones. Es una medición offline, no una prueba Lean ni una cota sobre toda compresión posible.

En profundidad 1, G7 lee 4738557 veces solo 22457 filas anteriores y G11 lee 4329424 veces solo 19079. En profundidad 2 las parejas son 2488523/15400 y 2359760/13940. Una tabla por índice evita reconstruir las entradas repetidas. Cada lectura participa aún en una resolución específica. Las dos bases iniciales tienen 6137 y 6785 máscaras distintas, con 5107 comunes. Una permutación biyectiva de variables y representantes no iguala estas bases. Ninguna inclusión directa, ni autorización para sustituir ramas. Esto no descarta una implicación geométrica nueva.

## Separación de costes

La cifra de 656,25 horas sale de 12741863 × 648,41/6303 + 11668545 × 1007,21/11175 segundos. Aplicar la tarifa rápida o la lenta a todo el archivo da 611,15 a 697,55 horas. Es una sensibilidad de dos terminales, sin valor de cota matemática o calendario. Incluye transporte, elaboración y replay en Lean, además de lint, staging, build y auditoría. Excluye la preparación externa. Los 631,56 y 992,81 segundos de Lean no desglosan transporte y replay. El perfil antiguo de 1618 segundos de cuatro igualdades corresponde a v11. No se lo puede descontar de v12.

La prueba de caché es [140](G7-RL-RR-PTR-140-RESULT.json). La preparación medida de las cuatro últimas importaciones consumió 5213,57 segundos una sola vez. El checker tardó 236,95 y 289,07 segundos, con 6357,37 segundos de trabajo total. En el mismo worker, comparar ruta, SHA de fuente, SHA de olean y mtime antes y después, retirar la salida temporal y restaurar el checkout, dejando la compilación auténtica de Lake. Conservar solo el prefijo común de ancestros aceptados en orden. Usar procesos separados para cada objetivo y parar ante divergencia. No importar hermanos. No hay caché portable verificada. A igualdad de preparación, duplicar esas cuatro compilaciones añadiría 86,89 minutos. El pico de 145 alcanzó 32000000000 bytes sin OOM. El perfil de 12 GiB no basta para estos ancestros profundos.

## Medición nueva y límites

Se eligió el centro de cada uno de los cuatro intervalos mayores y se tomaron cadenas completas hasta superar 1200 tokens. Las cuatro muestras cubren 4463 resoluciones y 195 filas. Lean 4.33.1, un hilo, mismo bloque por variante. Las fuentes están en bench149. Los workflows bench150 y bench151 reconstruyen las pruebas acotadas y comprueban sus axiomas. No son recibos oficiales. Descontar la compilación base del mismo archivo deja los siguientes tiempos agregados en una pasada.

|Variante|Segundos netos|Bytes adicionales de los cuatro cuerpos|
|---|---:|---:|
|Programa empaquetado, comparación numérica de todas las salidas|6,976|33017|
|Pivote explícito, comparación numérica|3,680|139290|
|Pruebas por salida, entradas acotadas|17,850|362012|
|Pivote explícito, igualdad colectiva de listas y transporte AllSat|6,021|241343|

Solo las dos últimas comparan pruebas unidas con hipótesis limitadas a las entradas reales. La última usa índice módulo el número de entradas, por lo que ninguna entrada de relleno es hipótesis. Pasa con propext, Classical.choice y Quot.sound. La mejora de 2,96 veces frente al transporte individual no amortiza la expansión de fuente frente al programa empaquetado. No se midió aquí la descarga de la hipótesis de entrada contra el padre real.

## Próxima puerta de decisión

Conservar el programa compacto y demostrar una sola igualdad de bloque entre las salidas calculadas y la página de destino. Llevar AllSat por esa igualdad una vez, usar carrySound para el estado siguiente y probar la correspondencia del banco heredado una sola vez en una reducción genuina mediante testigo por referencia. No copiar tablas profundas en cada prueba. El primer piloto natural es G11 [10514,11642), 22611 operaciones, 2419 slots, con su padre 4a9872b8… fijado en DAG-148. Antes de pagar, medir en Lean reducido la unión completa con el lector real y los límites de fuente. Después exigir el checker intacto, sin aceptar una igualdad o un dato de profiler como cierre.

El modelo de slots del generador actual escribe una vez por fila y reserva cada entrada externa. Cortar en ventanas máximas da 988 ventanas a 4096 slots. A 32768 daría 69 solo por capacidad, pendiente de demostrar el cambio de profundidad, tamaño de fuente, transporte y RAM. Aun sacando las entradas del estado, en las raíces mayores viven a la vez 10277 y 12873 resultados internos. Un cambio de índice solo no resuelve el problema.

Como prueba de viabilidad económica, el replay empaquetado reducido extrapola a 10,60 horas de CPU y la prueba colectiva a 9,15 horas, sin preparación, ancestros, unión al padre, auditorías ni límites de fuente. No sumar ambas variantes. A US$0,03/h, la primera consumiría US$0,318. Dos workers disjuntos con reparto ideal por volumen tardarían 5,54 horas de replay más preparación. Añadir solo un calentamiento por donante como en 140 y 141 (5213,57 y 824,12 s medidos para los últimos cuatro imports) produce aproximadamente 6,98 horas de pared y US$0,368 de cómputo agregado. Es un escenario optimista sin prueba de persistencia durante tantas horas. Incluso una preparación de 824,12 s para cada una de 18 raíces elevaría el coste a US$0,442 antes del transporte. La capacidad no comprometida de US$0,41 equivale a 13,67 horas y deja apenas 3,07 horas agregadas más allá del replay empaquetado. Por ello no se despacha un lote. Hace falta demostrar el transporte colectivo en una rama real y trasladar a capacidad gratuita los tramos que quepan. Ninguna estimación es una aceptación.
