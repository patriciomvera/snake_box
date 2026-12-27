from pathlib import Path
import sys
d=int(sys.argv[1])
s=Path('grid.py').read_text().replace('d=2415919113','d='+str(d)).replace('Grid','G'+str(d)+'_').replace('namespace Q6TwoAxis.Mid25','namespace Q6TwoAxis.Mid25.D'+str(d)).replace('end Q6TwoAxis.Mid25','end Q6TwoAxis.Mid25.D'+str(d)).replace('j+9','j+4').replace('len(l),9','len(l),4')
exec(s)
