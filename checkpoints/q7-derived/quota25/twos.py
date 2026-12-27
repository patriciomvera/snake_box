from pathlib import Path
import sys
d=int(sys.argv[1])
assert d.bit_count()==2
s=Path('grid.py').read_text().replace('d=2415919113','d='+str(d)).replace('Grid','G'+str(d)+'_').replace('namespace Q6TwoAxis.Mid25','namespace Q6TwoAxis.Mid25.D'+str(d)).replace('end Q6TwoAxis.Mid25','end Q6TwoAxis.Mid25.D'+str(d)).replace('j+9','j+2').replace('len(l),9','len(l),2').replace('],5)','],4)').replace('false 5','false 4').replace('true 5','true 4').replace('{d} 4','{d} 2').replace('if_neg (by decide),if_neg (by decide),if_neg (by decide)','if_neg (by decide),if_pos (by decide)')
exec(s)
