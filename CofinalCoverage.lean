import UnitedLeft
namespace OMA.S_oeis_a356677
open private NoSq Forced greedy_steps scan scan_good scan_of_prefix of_good from UnitedLeft
private theorem prefix_time (init : List ℕ) (a d : ℕ) : word init a <+: word init (a+d) := by
 induction d with
 | zero => exact ⟨[],by simp⟩
 | succ d ih => exact ih.trans (List.prefix_append ..)
private theorem cofinal_coverage (m : ℕ)
 (blocks : ∀ t, ∃ v : List ℕ, t ≤ m+v.length ∧ Forced (word [1] m) v ∧
    NoSq (word [1] m ++ v) ∧ scan 0 (word [1] m ++ v)) :
 ∀ k : ℕ, 2<k → ∀ i, s [k,1] (i+1)=s [1] i := by
 apply of_good;intro k hk t
 obtain ⟨v,ht,hf,hs,hscan⟩ := blocks t
 have h:=prefix_time [1] t (m+v.length-t)
 rw [show t+(m+v.length-t)=m+v.length by omega,greedy_steps m v hf hs] at h
 exact scan_good (scan_of_prefix h hscan) hk
#print axioms cofinal_coverage
end OMA.S_oeis_a356677
