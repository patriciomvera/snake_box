import sys,time
from stage import *
g=sys.argv[1]
while True:
 stage(g)
 if (root/'build'/g/'checked').exists():break
 time.sleep(20)
