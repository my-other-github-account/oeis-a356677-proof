import ChainBounds
namespace OMA.S_oeis_a356677
open private starts chain from ChainLoc
open private marksChain from ChainAlignment
open private chainBounds from ChainBounds
private theorem normalizedCuts (ns : List ℕ) (a p x) (ax : a  ≤  x) (xe : x+3226  ≤  a+2*p) (hx : starts ns x)
 (sq : ∀ i, a  ≤  i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ (s z : ℕ), s ≤ a ∧ s ≤ z ∧ z ≤ s+p ∧ starts ns z ∧ starts ns (z+p) ∧
 (∀ i, s ≤ i → i < s+p → (chain ns)[i]?=(chain ns)[i+p]?) := by
 obtain ⟨z,hz,hy,zm,az,ay⟩:=chainBounds ns a p x ax xe hx sq
 by_cases le : a ≤ z
 · exact ⟨a,z,le_refl _,le,zm,hz,hy,sq⟩
 · refine ⟨z,z,by omega,by omega,by omega,hz,hy,?_⟩
   intro i zi ie
   by_cases ai : a ≤ i
   · exact sq i ai (by omega)
   · have j : i-z<3226 := by omega
     have h:=(marksChain ns z hz).1 (i-z) j
     have g:=(marksChain ns (z+p) hy).1 (i-z) j
     rwa [show z+(i-z)=i by omega,←g,show z+p+(i-z)=i+p by omega] at h
#print axioms normalizedCuts
end OMA.S_oeis_a356677
