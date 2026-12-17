"""Run in the repository root. No downloaded evidence is needed.
Requires igraph 1.0.0 and numpy. Execute in order with the standard interpreter.
"""
from ternary_output import *
out=Path('formal/lean')
for n in range(1,7):
    L=compute(n)
    calculate(L)
    emit(n,L,out)
