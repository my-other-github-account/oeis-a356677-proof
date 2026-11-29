import AlignChunk
import PositiveAlias
namespace OMA.S_oeis_a356677
open private alignChunk from AlignChunk
-- Both tested offsets distinguish the two possible tag origins globally.
private theorem alignMarked (w : List ℕ) (start T : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (tags : ∀ y, start y → T y ∧ T (y+1634))
 (loc : ∀ t, T t → ∃ y, start y ∧ (t=y ∨ t=y+1634))
 (copyTag : ∀ z t, T z → (∀ j<9, w[z+j]?=w[t+j]?) → T t)
 (mid : ∀ y, start y → w[y+1633]? = some 2)
 (post : ∀ y, start y → w[y+3267]? ≠ some 2)
 (pre : ∀ y, start (y+1) → w[y]? ≠ some 2)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 apply alignChunk w start a p x ax xe origin sq
 · intro t eq
   obtain ⟨y,hy,h|h⟩ := loc t (copyTag x t (tags x origin).1 (fun j hj => eq j (by omega)))
   · simpa [h] using hy
   · exfalso;apply post y hy
     have h' := eq 1633 (by decide)
     rw [mid x origin,h,show y+1634+1633=y+3267 by omega] at h';exact h'.symm
 · intro t eq
   have ht : T (t+1) := copyTag (x+1634) (t+1) (tags x origin).2 (by
     intro j hj;simpa only [show x+1633+(1+j)=x+1634+j by omega,show t+(1+j)=t+1+j by omega] using eq (1+j) (by omega))
   obtain ⟨y,hy,h|h⟩ := loc _ ht
   · exfalso;apply pre t (h.symm ▸ hy)
     have e:=eq 0 (by decide);simp only [Nat.add_zero,mid x origin] at e;exact e.symm
   · exact ⟨y,hy,by omega⟩
#print axioms alignMarked
end OMA.S_oeis_a356677
