"""All 32768 signed labels, split only for memory use."""
from pathlib import Path
root=Path(__file__).resolve().parents[1]
for i in range(4):
    with (root/f'lean/SevenMoment{i}.lean').open('w')as o:
        L=lambda *args:print(*args,file=o)
        L('import SevenMoment\nnamespace SevenMoment\nset_option maxRecDepth 120000\nset_option maxHeartbeats 0')
        for j in range(i*64,(i+1)*64):
            L(f'theorem clock{j} : row {j} = true := by decide +kernel')
        L(f'#print axioms clock{j}\nend SevenMoment')
with (root/'lean/SevenMomentAll.lean').open('w') as o:
    L=lambda *args:print(*args,file=o)
    for i in range(4):L(f'import SevenMoment{i}')
    L("""namespace SevenMomentAll
open SevenMoment SevenFlags SevenSieve
set_option maxRecDepth 300000
set_option maxHeartbeats 0

theorem step {x : ℕ} {xs : List ℕ} (h : row x = true) (t : xs.all row = true) :
    (x::xs).all row = true := by rw [List.all_cons,h,t];rfl
""")
    L('def indices : List Nat := '+str(list(range(256))))
    L('theorem all_rows : (List.range 256).all row = true := by')
    L('  rw [show List.range 256 = indices by decide +kernel]\n  unfold indices')
    for i in range(256):L(f'  refine step clock{i} ?_')
    L('''  rfl

theorem exact_gram (g : Labels) (h : ∀ a ∈ g, a < 32768) :
    gram g = fastGram g := gram_eq all_rows h

#print axioms exact_gram
end SevenMomentAll''')
