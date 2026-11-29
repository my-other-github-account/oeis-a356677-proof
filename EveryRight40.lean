import FullEight40
namespace OMA.S_oeis_a356677
open private NoSq big B Z D everyLeft noSq_prefix big_step last_cat_at top_ruler grounded39 from UnitedLeft
open private fullEight40 from FullEight40
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000
private theorem right40 {w z : List ℕ} {m : ℕ} (tailm : w[w.length-1]?=some m) (absent : m ∉ z)
 (sfz : NoSq z) (small : NoSq (w++z.take 8)) (ground : ∀ j, w[j]?=some 1 → w[j+1]?≠some 2)
 (one : z[7]?=some 1) (two : z[8]?=some 2) : NoSq (w++z) := by
 intro a p hp hb hs
 simp only [List.length_append] at hb
 by_cases zz : w.length ≤ a
 · apply sfz (a-w.length) p hp (by omega);intro j hj hk
   have e:=hs (w.length+j) (by omega) (by omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e;simpa [Nat.add_assoc] using e
 by_cases short : a+2*p ≤ w.length+8
 · apply small a p hp (by simp;omega);intro i hi hj
   have eq (j : ℕ) (h : j < a+2*p) : (w++z.take 8)[j]?=(w++z)[j]? := by
     by_cases e : j<w.length
     · rw [List.getElem?_append_left e,List.getElem?_append_left e]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs i hi hj
 have mid : a+p ≤ w.length-1 := by
   by_contra! h
   have e:=hs (w.length-1) (by omega) h
   rw [List.getElem?_append_left (by omega),tailm,List.getElem?_append_right (by omega)] at e
   exact absent (List.mem_of_getElem? e.symm)
 have eq (j : ℕ) (hj : j=7 ∨ j=8) : w[w.length+j-p]? = z[j]? := by
   have e:=hs (w.length+j-p) (by omega) (by omega)
   rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show w.length+j-p+p-w.length=j by omega] at e;exact e
 apply ground _ ((eq 7 (Or.inl rfl)).trans one)
 rw [show w.length+7-p+1=w.length+8-p by omega];exact (eq 8 (Or.inr rfl)).trans two
private theorem everyRight (n : ℕ) : NoSq (big B (n+1) ++ Z) := by
 apply right40 (m:=n+5) _ _ (noSq_prefix (everyLeft 0)) (fullEight40 n) (grounded39 _) (by decide) (by decide)
 · rw [big_step]; simp only [← List.append_assoc];exact last_cat_at (top_ruler _)
 · intro hx
   have h : Z.all (· ≤ 3) := by decide
   have := of_decide_eq_true (List.all_eq_true.mp h _ hx);omega
#print axioms everyRight
end OMA.S_oeis_a356677
