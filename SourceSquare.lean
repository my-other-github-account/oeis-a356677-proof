import DecodeCut
namespace OMA.S_oeis_a356677
open private decodeCut from DecodeCut
open private enc revEnc from DecodeRev
open private Z from UnitedLeft
private theorem sourceSquare (u l r : List ℕ) (hu : u ≠ []) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ pre v post, v ≠ [] ∧ l++u++r=pre++v++v++post := by
 obtain ⟨a,b,hab,⟨post,hr⟩,⟨x,hx⟩⟩:=decodeCut u l r d k len right left
 have hl:=congrArg List.reverse hx
 simp only [List.reverse_append,List.reverse_reverse] at hl
 refine ⟨x.reverse,b++a,post,?_,?_⟩
 · intro e;apply hu;simp_all
 · rw [←hl,←hr,hab];simp [List.append_assoc]
#print axioms sourceSquare
end OMA.S_oeis_a356677
