import ForceLevel
namespace OMA.S_oeis_a356677
open private B Z big ruler Forced force_pad force_cat force_ruler from UnitedLeft
open private forceLevel from ForceLevel
open private enc from DecodeRev
open private enc_app from DecodeCut
open private D from EndpointD
private def extra (r : List ℕ) := r.flatMap (fun n => big B n++Z)
private theorem forceSequence (l r : List ℕ) (source : Forced l r)
 (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced (enc l++Z) (extra r) := by
 induction r generalizing l with
 | nil => trivial
 | cons n r ih =>
   change Forced (enc l++Z) ((big B n++Z)++extra r)
   apply force_cat.mpr;constructor
   · apply force_cat.mpr;exact ⟨forceLevel l n source.1 base,by simpa only [List.append_assoc] using force_pad (zero n) (enc l)⟩
   · have h:=ih (l++[n]) source.2
     simpa [enc_app,enc,D,List.append_assoc] using h
private theorem forceRulerChain (k : ℕ) (base : Forced Z (big B 0)) (zero : ∀ n, Forced (Z++big B n) Z) : Forced Z (extra (ruler k)) := forceSequence [] _ (force_ruler k) base zero
#print axioms forceRulerChain
end OMA.S_oeis_a356677
