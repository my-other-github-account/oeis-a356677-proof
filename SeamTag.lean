import TagPositions
namespace OMA.S_oeis_a356677
open private tag from TagPositions
open private Z from UnitedLeft
set_option maxRecDepth 64000
set_option maxHeartbeats 1500000
private theorem seamTagTable : ∀ i : Fin 8,
    Z.drop (3226-(i.val+1)) ≠ tag.take (i.val+1) ∧
    Z.take (9-(i.val+1)) ≠ tag.drop (i.val+1) := by decide
private theorem noStraddlingTag (k : ℕ) (hk : 0<k) (hk' : k<9) :
    Z.drop (Z.length-k) ≠ tag.take k ∧ Z.take (9-k) ≠ tag.drop k := by
 have len : Z.length=3226 := by decide
 have h := seamTagTable ⟨k-1,by omega⟩
 simpa only [len,show k-1+1=k by omega] using h
#print axioms noStraddlingTag
end OMA.S_oeis_a356677
