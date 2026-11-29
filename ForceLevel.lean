import RulerChain
namespace OMA.S_oeis_a356677
open private B Z big big_step ruler center liftLast Forced actualD forced45 raised_double force_pad force_cat ends_decompose ends_twice force_ruler from UnitedLeft
open private enc from DecodeRev
open private D from EndpointD
open private dpos from DecodeRev
open private enc_app from DecodeCut
set_option maxRecDepth 64000
private theorem endsEnc (l : List ℕ) (h : EndsSq l) : EndsSq (enc l) := by
 obtain ⟨p,t,ne,ht⟩:=ends_decompose h;rw [ht,enc_app,enc_app];apply ends_twice
 cases t with
 | nil => contradiction
 | cons m ms =>
   intro he;have e:=congrArg List.length he;change (D m++enc ms).length=0 at e;rw [List.length_append] at e;have := dpos m;omega
private theorem forceLevel (l : List ℕ) (n : ℕ) (ok : ∀ b<n, EndsSq (l++[b])) (base : Forced Z (big B 0)) : Forced (enc l++Z) (big B n) := by
 induction n with
 | zero => exact force_pad base _
 | succ n ih =>
   have old:=ih (fun b hb => ok b (by omega))
   have es:=endsEnc _ (ok n (by omega));rw [enc_app] at es
   have raise:=raised_double old (by simpa [enc,D,List.append_assoc] using es)
   have idB : B=actualD++[2,0,1,0,3] := by rfl
   have f:=forced45 n;change Forced (liftLast (big (actualD++[2,0,1,0,3]) n)) _ at f;rw [←idB] at f
   rw [big_step];simp only [List.append_assoc];apply force_cat.mpr
   exact ⟨raise,by simpa only [List.append_assoc] using force_pad f (enc l++Z)⟩
#print axioms forceLevel
end OMA.S_oeis_a356677
