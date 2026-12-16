/- Check every supplied decoder on recomputed integer columns.
Regenerate with emitSlices.py. -/
import SevenSlices
namespace SevenSliceAudit
open SevenFlags SevenFlagData SevenSlices
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def d0 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec0 : decodesAll g0 d0 = true := by decide +kernel
def d1 : Decoder := ⟨3,[3, 4, 5],[64, 32, 16, 112, 8, 104, 88, 56],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec1 : decodesAll g1 d1 = true := by decide +kernel
def d2 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec2 : decodesAll g2 d2 = true := by decide +kernel
def d3 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec3 : decodesAll g3 d3 = true := by decide +kernel
def d4 : Decoder := ⟨69,[1, 3, 4],[32, 16, 8, 56, 2, 50, 42, 26],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec4 : decodesAll g4 d4 = true := by decide +kernel
def d5 : Decoder := ⟨9,[1, 4, 5],[64, 32, 16, 112, 2, 98, 82, 50],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec5 : decodesAll g5 d5 = true := by decide +kernel
def d6 : Decoder := ⟨13,[1, 4, 5],[64, 32, 16, 112, 2, 98, 82, 50],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec6 : decodesAll g6 d6 = true := by decide +kernel
def d7 : Decoder := ⟨9,[1, 4, 5],[68, 36, 20, 116, 6, 102, 86, 54],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec7 : decodesAll g7 d7 = true := by decide +kernel
def d8 : Decoder := ⟨13,[1, 4, 5],[64, 32, 16, 112, 2, 98, 82, 50],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 1],3⟩
theorem dec8 : decodesAll g8 d8 = true := by decide +kernel
def d9 : Decoder := ⟨11,[2, 5, 6],[16, 80, 48, 112, 20, 84, 52, 116],[7, 0, 3, 4, 5, 2, 1, 6],[2, 2, 0, 0, 0, 0],1⟩
theorem dec9 : decodesAll g9 d9 = true := by decide +kernel
def d10 : Decoder := ⟨65,[2, 3, 4],[32, 16, 8, 56, 4, 52, 44, 28],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec10 : decodesAll g10 d10 = true := by decide +kernel
def d11 : Decoder := ⟨69,[1, 3, 4],[32, 16, 8, 56, 2, 50, 42, 26],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec11 : decodesAll g11 d11 = true := by decide +kernel
def d12 : Decoder := ⟨69,[1, 3, 4],[32, 16, 8, 56, 2, 50, 42, 26],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec12 : decodesAll g12 d12 = true := by decide +kernel
def d13 : Decoder := ⟨7,[3, 4, 6],[32, 96, 16, 80, 8, 72, 56, 120],[0, 5, 4, 1, 2, 7, 6, 3],[0, 0, 0, 0, 0, 1],1⟩
theorem dec13 : decodesAll g13 d13 = true := by decide +kernel
def d14 : Decoder := ⟨2,[3, 4, 5],[64, 32, 16, 112, 8, 104, 88, 56],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec14 : decodesAll g14 d14 = true := by decide +kernel
def d15 : Decoder := ⟨10,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec15 : decodesAll g15 d15 = true := by decide +kernel
def d16 : Decoder := ⟨10,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec16 : decodesAll g16 d16 = true := by decide +kernel
def d17 : Decoder := ⟨3,[3, 4, 5],[64, 32, 16, 112, 8, 104, 88, 56],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec17 : decodesAll g17 d17 = true := by decide +kernel
def d18 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec18 : decodesAll g18 d18 = true := by decide +kernel
def d19 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec19 : decodesAll g19 d19 = true := by decide +kernel
def d20 : Decoder := ⟨2,[3, 4, 5],[65, 33, 17, 113, 9, 105, 89, 57],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec20 : decodesAll g20 d20 = true := by decide +kernel
def d21 : Decoder := ⟨10,[2, 4, 5],[65, 33, 17, 113, 5, 101, 85, 53],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec21 : decodesAll g21 d21 = true := by decide +kernel
def d22 : Decoder := ⟨10,[2, 4, 5],[65, 33, 17, 113, 5, 101, 85, 53],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec22 : decodesAll g22 d22 = true := by decide +kernel
def d23 : Decoder := ⟨3,[3, 4, 5],[64, 32, 16, 112, 8, 104, 88, 56],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec23 : decodesAll g23 d23 = true := by decide +kernel
def d24 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 5, 7, 0, 2, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec24 : decodesAll g24 d24 = true := by decide +kernel
def d25 : Decoder := ⟨11,[2, 4, 5],[64, 32, 16, 112, 4, 100, 84, 52],[4, 6, 0, 2, 5, 7, 1, 3],[0, 0, 0, 0, 0, 0],3⟩
theorem dec25 : decodesAll g25 d25 = true := by decide +kernel
def d26 : Decoder := ⟨3,[3, 4, 5],[64, 32, 16, 112, 8, 104, 88, 56],[0, 7, 4, 3, 2, 5, 6, 1],[0, 0, 0, 0, 0, 0],1⟩
theorem dec26 : decodesAll g26 d26 = true := by decide +kernel
def d27 : Decoder := ⟨11,[2, 4, 6],[32, 96, 48, 112, 4, 68, 20, 84],[0, 4, 3, 7, 2, 6, 1, 5],[3, 0, 1, 0, 0, 0],1⟩
theorem dec27 : decodesAll g27 d27 = true := by decide +kernel
def d28 : Decoder := ⟨7,[3, 4, 6],[32, 96, 16, 80, 40, 104, 24, 88],[4, 3, 0, 7, 6, 1, 2, 5],[0, 1, 0, 0, 0, 0],1⟩
theorem dec28 : decodesAll g28 d28 = true := by decide +kernel
def d29 : Decoder := ⟨3,[2, 3, 4],[96, 80, 40, 24, 36, 20, 108, 92],[2, 7, 6, 3, 0, 5, 4, 1],[0, 2, 0, 0, 0, 0],1⟩
theorem dec29 : decodesAll g29 d29 = true := by decide +kernel

theorem step {g : Labels} {l : List Labels} {d : Decoder}
    (h : decodesAll g d = true) (k : ∀ u ∈ l, Solves u) :
    ∀ u ∈ g::l, Solves u := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|hu
  · exact recover h
  · exact k _ hu

theorem all_groups : ∀ h ∈ groups, Solves h := by
  unfold groups
  refine step dec0 ?_
  refine step dec1 ?_
  refine step dec2 ?_
  refine step dec3 ?_
  refine step dec4 ?_
  refine step dec5 ?_
  refine step dec6 ?_
  refine step dec7 ?_
  refine step dec8 ?_
  refine step dec9 ?_
  refine step dec10 ?_
  refine step dec11 ?_
  refine step dec12 ?_
  refine step dec13 ?_
  refine step dec14 ?_
  refine step dec15 ?_
  refine step dec16 ?_
  refine step dec17 ?_
  refine step dec18 ?_
  refine step dec19 ?_
  refine step dec20 ?_
  refine step dec21 ?_
  refine step dec22 ?_
  refine step dec23 ?_
  refine step dec24 ?_
  refine step dec25 ?_
  refine step dec26 ?_
  refine step dec27 ?_
  refine step dec28 ?_
  refine step dec29 ?_
  simp
#print axioms all_groups
end SevenSliceAudit
