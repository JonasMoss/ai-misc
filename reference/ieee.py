"""Exact positive IEEE encodings. Infinity is also the final output index."""
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
import struct

@dataclass(frozen=True)
class Format:
    size: int
    fraction: int
    bias: int
    code: str

    @property
    def inf(self):
        return (2*self.bias+1)<<self.fraction

    def decode(self,k):
        if type(k) is not int or not 0<=k<=self.inf:
            raise ValueError('expected unsigned nonnegative IEEE word')
        return struct.unpack('>'+self.code,k.to_bytes(self.size//8,'big'))[0]

    def exact(self,k):
        if type(k) is not int or not 0<k<self.inf:
            raise ValueError('expected a positive finite IEEE word')
        return Fraction(self.decode(k))

    @lru_cache(maxsize=8192)
    def midpoint(self,k):
        if not 0<=k<self.inf: raise ValueError(k)
        lo=Fraction(self.decode(k))
        hi=self.exact(k+1) if k+1<self.inf else 1<<(self.bias+1)
        return (lo+hi)/2

FORMATS={16:Format(16,10,15,'e'),32:Format(32,23,127,'f'),64:Format(64,52,1023,'d')}
