import SourceSquare
import NormalizedCuts
namespace OMA.S_oeis_a356677
open private starts chain from ChainLoc
open private D from EndpointD
open private enc from DecodeRev
open private enc_app from DecodeCut
open private Z B big from UnitedLeft
private theorem chainEnc (ns : List ℕ) : chain ns=enc ns++Z := by
 induction ns with
 | nil => rfl
 | cons n ns ih => simp [chain,enc,List.flatMap_cons,D,ih,List.append_assoc]
private theorem cutsSplit (ns : List ℕ) (x y : ℕ) (lt : x < y) (hx : starts ns x) (hy : starts ns y) :
 ∃ l u r, ns=l++u++r ∧ x=(enc l).length ∧ y=x+(enc u).length := by
 have one (v : List ℕ) (z : ℕ) (hz : starts v z) : ∃ pre post, v=pre++post ∧ z=(enc pre).length := by
   induction v generalizing z with
   | nil => exact ⟨[],[],rfl,hz⟩
   | cons n ns ih =>
     rcases hz with h|⟨t,ht,h⟩
     · exact ⟨[],n::ns,rfl,h⟩
     · obtain ⟨pre,post,he,hp⟩:=ih t ht
       exact ⟨n::pre,post,by simp [he],by simpa [enc,D,List.length_append,Nat.add_assoc] using h.trans (congrArg (_+·) hp)⟩
 induction ns generalizing x y with
 | nil => change x=0 at hx;change y=0 at hy;omega
 | cons n ns ih =>
   rcases hx with h|⟨v,hv,ev⟩
   · obtain ⟨pre,post,he,hp⟩:=one _ y hy;exact ⟨[],pre,post,he,h,by simpa [h] using hp⟩
   · rcases hy with h|⟨w,hw,ew⟩
     · omega
     · obtain ⟨l,u,r,he,el,eu⟩:=ih v w (by omega) hv hw
       exact ⟨n::l,u,r,by simp [he],by simp [enc,D,List.length_append] at *;omega,by omega⟩
#print axioms cutsSplit
end OMA.S_oeis_a356677
