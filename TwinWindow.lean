import Statement
namespace OMA.S_oeis_a356677
private def sameAt (w : List ℕ) (x y k : ℕ) := ∀ j < k, w[x+j]?  = w[y+j]? 
-- Two nonoverlapping windows cannot both lack a second occurrence in a square.
private theorem twinWindow (w : List ℕ) (a p x y k : ℕ) (hp : 0<p) (ax : a ≤ x)
 (xy : x+k ≤ y) (ye : y+k ≤ a+2*p)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? =w[i+p]? ) :
 ∃ z t, (z=x ∨ z=y) ∧ a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
 have copy (z) (az : a ≤ z) (ze : z+k ≤ a+2*p) (side : z+k ≤ a+p ∨ a+p ≤ z) :
     ∃ t, a ≤ t ∧ t+k ≤ a+2*p ∧ (t+p=z ∨ z+p=t) ∧ sameAt w z t k := by
   rcases side with l|r
   · refine ⟨z+p,by omega,by omega,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,by omega,by omega,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+k ≤ a+p ∨ a+p ≤ x
 · obtain ⟨t,ht⟩:=copy x ax (by omega) h; exact ⟨x,t,Or.inl rfl,ht⟩
 · obtain ⟨t,ht⟩:=copy y (by omega) ye (Or.inr (by omega)); exact ⟨y,t,Or.inr rfl,ht⟩
#print axioms twinWindow
end OMA.S_oeis_a356677
