"""Binary16 Gamma shape from a binary16 gap. No third-party dependencies."""
from pathlib import Path
from struct import unpack_from
from ieee import FORMATS
import hashlib

data=(Path(__file__).resolve().parents[1]/'results/shape16.bin').read_bytes()
if hashlib.sha256(data).hexdigest()!='fe36aa91b98ad5fe77c17dcc381773691347bdcda32ecbb298087fcd691bcc91':
    raise ValueError('unexpected Gamma table contents')

def shape_word(k):
    if type(k) is not int or not 0<k<0x7c00:
        raise ValueError('expected a positive finite binary16 gap encoding')
    return unpack_from('<H',data,2*(k-1))[0]

if __name__=='__main__':
    import sys
    for arg in sys.argv[1:] or ['0x0e00']:
        k=int(arg,0)
        y=shape_word(k)
        print(arg,'->',hex(y),FORMATS[16].decode(y))
