import CutsSplit
namespace OMA.S_oeis_a356677
open private normalizedCuts from NormalizedCuts
open private cutsSplit chainEnc from CutsSplit
open private enc revEnc from DecodeRev
open private revId enc_app from DecodeCut
open private sourceSquare from SourceSquare
open private starts chain from ChainLoc
open private Z from UnitedLeft
private theorem fullZSource (ns : List ℕ) (a p x : ℕ) (hp : 0<p) (ax : a ≤ x) (xe : x+3226 ≤ a+2*p) (hx : starts ns x)
 (sq : ∀ i, a ≤ i → i < a+p → (chain ns)[i]?=(chain ns)[i+p]?) :
 ∃ pre v post, v ≠ [] ∧ ns=pre++v++v++post := by
 obtain ⟨s,z,_,sz,zm,hz,hy,ss⟩:=normalizedCuts ns a p x ax xe hx sq
 obtain ⟨l,u,r,he,el,eu⟩:=cutsSplit ns z (z+p) (by omega) hz hy
 have pu : (enc u).length=p := by omega
 have w : chain ns=enc l++(enc u++(enc r++Z)) := by rw [chainEnc,he,enc_app,enc_app];simp [List.append_assoc]
 let d:=s+p-z
 let k:=z-s
 have dk : d+k=(enc u).length := by dsimp [d,k];omega
 have hu : u≠[] := by rintro rfl;change 0=p at pu;omega
 rw [he];apply sourceSquare u l r hu d k dk
 · apply List.ext_getElem?;intro j
   by_cases h : j<d
   · simp only [List.getElem?_take_of_lt h]
     have b : z+j<s+p := by dsimp [d] at h;omega
     have e:=ss (z+j) (by omega) b
     rw [w,List.getElem?_append_right (by omega),show z+j-(enc l).length=j by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show z+j+p-(enc l).length=p+j by omega,List.getElem?_append_right (by omega),show p+j-(enc u).length=j by omega] at e
     exact e
   · simp [List.getElem?_take,show ¬ j<d from h]
 · rw [revId,revId];apply List.ext_getElem?;intro j
   by_cases h : j<k
   · simp only [List.getElem?_take_of_lt h]
     have jl : j<(enc l).length := by dsimp [k] at h;omega
     have ju : j<(enc u).length := by omega
     rw [List.getElem?_reverse ju,List.getElem?_reverse jl]
     have e:=ss (z-1-j) (by dsimp [k] at h;omega) (by omega)
     rw [w,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),List.getElem?_append_left (by omega)] at e
     convert e.symm using 1 <;> congr 1 <;> omega
   · simp [List.getElem?_take,show ¬ j<k from h]
#print axioms fullZSource
end OMA.S_oeis_a356677
