import DecodeRev
namespace OMA.S_oeis_a356677
open private D symMis posBig from EndpointD
open private enc revEnc peelRev dpos from DecodeRev
open private Z B big from UnitedLeft
private theorem revId (u : List ℕ) : revEnc u.reverse=(enc u).reverse := by simp [revEnc,enc,List.reverse_flatMap,Function.comp_def]
private theorem enc_app (u v : List ℕ) : enc (u++v)=enc u++enc v := by simp [enc]
private theorem decodeCut (u l r : List ℕ) (d k : ℕ) (len : d+k=(enc u).length)
 (right : (enc u).take d=(enc r++Z).take d)
 (left : (revEnc u.reverse).take k=(revEnc l.reverse).take k) :
 ∃ a b, u=a++b ∧ a <+: r ∧ b.reverse <+: l.reverse := by
 induction u generalizing r d with
 | nil => exact ⟨[],[],rfl,by simp,by simp⟩
 | cons n ns ih =>
   change d+k=(D n++enc ns).length at len
   rw [List.length_append] at len
   by_cases hd : (D n).length ≤ d
   · cases r with
     | nil =>
       have h:=congrArg List.length right
       change ((D n++enc ns).take d).length=(Z.take d).length at h
       rw [List.length_take,List.length_take,List.length_append] at h
       have hp:=posBig n;change (Z++big B n).length ≤ d at hd
       change min d ((Z++big B n).length+(enc ns).length)=_ at h
       simp only [List.length_append] at hd h;omega
     | cons m ms =>
       have eq : n=m := by
         by_contra ne
         obtain ⟨i,hn,hm,bad⟩:=symMis n m ne
         let j:=Z.length+i
         have bound : j<d := by change (Z++big B n).length ≤ d at hd;rw [List.length_append] at hd;dsimp [j];omega
         have e:=congrArg (fun w : List ℕ => w[j]?) right
         simp only [List.getElem?_take_of_lt bound] at e
         change ((Z++big B n)++enc ns)[j]?=(((Z++big B m)++enc ms)++Z)[j]? at e
         simp only [List.append_assoc,List.getElem?_append_right (show Z.length ≤ j by dsimp [j];omega),show j-Z.length=i by dsimp [j];omega,List.getElem?_append_left hn,List.getElem?_append_left hm] at e
         exact bad e
       subst m
       have rr : (enc ns).take (d-(D n).length)=(enc ms++Z).take (d-(D n).length) := by
         change (D n++enc ns).take d=((D n++enc ms)++Z).take d at right
         simpa [List.append_assoc,List.take_append] using right
       have ll : (revEnc ns.reverse).take k=(revEnc l.reverse).take k := by
         rw [←left,revId,revId];change (enc ns).reverse.take k=(D n++enc ns).reverse.take k
         simp only [List.reverse_append,List.take_append,List.length_reverse];rw [Nat.sub_eq_zero_of_le (by omega)];simp
       obtain ⟨a,b,hab,ha,hb⟩:=ih ms (d-(D n).length) (by omega) rr ll
       exact ⟨n::a,b,by simp [hab],by simpa using ha,hb⟩
   · refine ⟨[],n::ns,rfl,by simp,peelRev _ _ _ left ?_⟩
     intro a m b eq
     have h:=congrArg List.reverse eq
     simp only [List.reverse_reverse,List.reverse_append,List.reverse_cons] at h
     have e : (D n).length + (revEnc a).length ≤ (D n).length+(enc ns).length := by
       apply Nat.add_le_add_left
       have suf : a.reverse <:+ ns := by
         have e : n::ns = (b.reverse++[m])++a.reverse := h
         generalize hc : b.reverse++[m]=c at e
         cases c with
         | nil => have hlen:=congrArg List.length hc;simp at hlen
         | cons v vs => exact ⟨vs,List.cons.inj e |>.2.symm⟩
       obtain ⟨z,hz⟩:=suf
       rw [←hz,enc_app];have hr:=revId a.reverse;simp only [List.reverse_reverse] at hr;rw [hr,List.length_reverse,List.length_append];omega
     omega
#print axioms decodeCut
end OMA.S_oeis_a356677
