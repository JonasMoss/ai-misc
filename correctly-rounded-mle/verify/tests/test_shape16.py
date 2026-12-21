"""cr_gamma_shape_f16 on every positive finite binary16 gap, against the
Arb table verify/results/shape16.bin."""
import cr
from shape16 import shape_word

_, f16 = cr.shape()
bad = [(k, f16(k), shape_word(k)) for k in range(1, 0x7c00) if f16(k) != shape_word(k)]
assert not bad, bad[:5]
print(0x7c00 - 1, 'binary16 shapes match the Arb table')
