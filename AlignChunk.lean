import TwinWindow
namespace OMA.S_oeis_a356677
-- A complete zero chunk forces the period to be a difference of chunk starts.
private theorem alignChunk (w : List ℕ) (start : ℕ → Prop) (a p x : ℕ)
 (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (origin : start x)
 (sq : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
 (first : ∀ t, (∀ j < 1634, w[x+j]? = w[t+j]?) → start t)
 (second : ∀ t, (∀ j < 10, w[x+1633+j]? = w[t+j]?) → ∃ y, start y ∧ t=y+1633) :
 ∃ y, start y ∧ (y+p=x ∨ x+p=y) := by
 have copy (z k : ℕ) (az : a≤z) (ze : z+k≤a+2*p) (side : z+k≤a+p ∨ a+p≤z) :
     ∃ t, (t+p=z ∨ z+p=t) ∧ ∀ j<k, w[z+j]?=w[t+j]? := by
   rcases side with l|r
   · refine ⟨z+p,Or.inr rfl,?_⟩
     intro j hj; simpa only [show z+p+j=z+j+p by omega] using sq (z+j) (by omega) (by omega)
   · refine ⟨z-p,Or.inl (by omega),?_⟩
     intro j hj; have h:=sq (z-p+j) (by omega) (by omega)
     rwa [show z-p+j+p=z+j by omega, eq_comm] at h
 by_cases h : x+1634≤a+p ∨ a+p≤x
 · obtain ⟨t,ht,he⟩:=copy x 1634 ax (by omega) h
   exact ⟨t,first t he,ht⟩
 · obtain ⟨t,ht,he⟩:=copy (x+1633) 10 (by omega) (by omega) (Or.inr (by omega))
   obtain ⟨y,hy,ety⟩:=second t he
   exact ⟨y,hy,by omega⟩
#print axioms alignChunk
end OMA.S_oeis_a356677
