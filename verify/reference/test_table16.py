"""Direct half rounding vs a correctly rounded binary32 intermediate."""
from shape16 import shape_word
from gamma32 import solve,value,bits
from ieee import FORMATS
import struct
f=FORMATS[16]
wrong=[]
for k in range(1,f.inf):
    y=shape_word(k)
    a=value(solve(bits(f.decode(k)))[0])
    try: z=int.from_bytes(struct.pack('<e',a),'little')
    except OverflowError: z=f.inf
    if y!=z: wrong.append((k,y,z))
print(len(wrong),'double rounding differences',wrong[:8])
assert wrong==[(0xe00,0x6555,0x6556),(11580,17991,17990),(29678,1033,1032)]
