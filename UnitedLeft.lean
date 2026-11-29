import Statement
namespace OMA.S_oeis_a356677
private theorem ends_mono (k : ℕ) (w : List ℕ) (h : EndsSq w) : EndsSq (k::w) := by
  obtain ⟨l,hl,hw,he⟩ := h
  refine ⟨l, hl, by simp; omega, ?_⟩
  simp only [List.length_cons]
  rw [show w.length + 1 - l = (w.length - l)+1 by omega,
    show w.length + 1 - 2*l = (w.length - 2*l)+1 by omega]
  simpa using he
private theorem ends_new (k : ℕ) (w : List ℕ) (h : EndsSq (k::w)) (hw : ¬ EndsSq w) :
    ∃ l, 0 < l ∧ 2*l = w.length+1 ∧ w.drop (l-1) = (k::w).take l := by
  obtain ⟨l,hl,hn,he⟩ := h
  simp only [List.length_cons] at hn he
  by_cases ha : 2*l ≤ w.length
  · exfalso; apply hw; refine ⟨l,hl,ha,?_⟩
    rw [show w.length+1-l = (w.length-l)+1 by omega,
      show w.length+1-2*l = (w.length-2*l)+1 by omega] at he
    simpa using he
  · refine ⟨l,hl,by omega,?_⟩
    rw [show w.length+1-l = (l-1)+1 by omega, show w.length+1-2*l=0 by omega] at he
    simpa using he
private def Good (k : ℕ) (w : List ℕ) : Prop := ∀ j, w[j]? = some k → w[j+1]? ≠ some 1
private theorem safe_prepend {k : ℕ} {w : List ℕ} (hk : 2 < k) (h1 : w[0]? = some 1) (hg : Good k w) (hs : ¬ EndsSq w) : ¬ EndsSq (k::w) := by
  intro h
  obtain ⟨l,hl,_,he⟩ := ends_new k w h hs
  have ha := congrArg (fun z : List ℕ => z[0]?) he
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_take_of_lt hl, List.getElem?_cons_zero] at ha
  have hl2 : 1 < l := by
    by_contra! hn
    have : l=1 := by omega
    subst l; simp at ha; rw [h1] at ha; simp at ha; omega
  have hb := congrArg (fun z : List ℕ => z[1]?) he
  simp only [List.getElem?_drop, List.getElem?_take_of_lt hl2, List.getElem?_cons_succ] at hb
  exact hg _ ha (hb.trans h1)
private theorem next_ok (w : List ℕ) : ¬ EndsSq (w ++ [next w]) := by
  apply Nat.sInf_mem (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
  refine ⟨w.sum + 1, ?_⟩
  intro ⟨l, hl, hn, he⟩
  simp only [List.length_append, List.length_singleton] at he hn
  have e := congrArg (fun t : List ℕ => t[l-1]?) he
  rw [List.getElem?_drop, List.getElem?_take_of_lt (by omega), List.getElem?_drop] at e
  rw [show w.length+1-l+(l-1)=w.length by omega, List.getElem?_append_right (by omega), Nat.sub_self] at e
  rw [List.getElem?_append_left (by omega)] at e
  simp only [List.getElem?_cons_zero] at e
  have hh := List.mem_of_getElem? e.symm
  have := List.le_sum_of_mem hh
  omega
private theorem next_cons_eq {w : List ℕ} {k : ℕ} (hs : ¬ EndsSq (k::(w ++ [next w]))) : next (k::w) = next w := by
  apply le_antisymm
  · exact Nat.sInf_le (s := {m : ℕ | ¬ EndsSq ((k::w) ++ [m])}) hs
  · apply Nat.sInf_le (s := {m : ℕ | ¬ EndsSq (w ++ [m])})
    intro he; exact next_ok (k::w) (ends_mono k _ he)
private theorem len_one (n : ℕ) : (word [1] n).length = n+1 := by
  induction n with | zero => rfl | succ n ih => simp [word, ih]
private theorem first_one (n : ℕ) : (word [1] n)[0]? = some 1 := by
  induction n with | zero => rfl | succ n ih => rw [word, List.getElem?_append_left (show 0 < (word [1] n).length by rw [len_one]; omega)]; exact ih
private theorem of_good (HG : ∀ k, 2 < k → ∀ n, Good k (word [1] n)) : ∀ k : ℕ, 2 < k → ∀ i, s [k,1] (i+1) = s [1] i := by
  intro k hk
  have he : ∀ n, word [k,1] n = k :: word [1] n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      have h := safe_prepend hk (first_one (n+1)) (HG _ hk _) (next_ok (word [1] n))
      simp only [word, ih, next_cons_eq h, List.cons_append]
  intro i
  simp only [s, he, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
  rw [word, List.getElem?_append_left (by rw [len_one]; omega)]

private def scan : ℕ → List ℕ → Bool
  | _, [] => true
  | p, x::w => (!(decide (2 < p) && decide (x = 1))) && scan x w
private theorem scan_cat {u v : List ℕ} {p : ℕ} (hu : scan p u) (hv : ∀ q, scan q v) : scan p (u++v) := by
  induction u generalizing p with
  | nil => exact hv p
  | cons a u ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hu ⊢; exact ⟨hu.1, ih hu.2⟩
private theorem scan_good {u : List ℕ} {p k : ℕ} (hs : scan p u) (hk : 2 < k) : Good k u := by
  induction u generalizing p with
  | nil => simp [Good]
  | cons a w ih =>
    simp only [scan, Bool.and_eq_true] at hs
    intro j hj; cases j with
    | zero => simp at hj; subst a; cases w with
              | nil => simp
              | cons b w => simp [scan, hk] at hs; simpa using hs.2.1
    | succ j => exact ih hs.2 j hj
private def pairs : List ℕ → List ℕ
  | [] => []
  | x::xs => 0::(x+1)::pairs xs
private theorem scan_pairs (p) (xs) : scan p (pairs xs) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simpa [pairs, scan] using ih (x+1)
private def liftLast (xs : List ℕ) := xs.modifyLast (·+1)
private def ruler : ℕ → List ℕ
  | 0 => [0]
  | n+1 => pairs (ruler n)
private def positiveCode (b : List ℕ) : ℕ → List ℕ
  | 0 => let h := b ++ ruler 3; h ++ [0,1,2,0,1] ++ h
  | n+1 => let h := liftLast (positiveCode b n) ++ ruler (n+4); h ++ [0,1,2,0,1] ++ h
private def morph (z b : List ℕ) : ℕ → List ℕ
  | 0 => z
  | n+1 => pairs (positiveCode b n)
private theorem scan_morphic (p) (z b u : List ℕ) (hz : ∀ q, scan q z) : scan p (u.flatMap (morph z b)) := by
  induction u generalizing p with
  | nil => rfl
  | cons a u ih =>
    rw [List.flatMap_cons]; apply scan_cat _ ih
    cases a with
    | zero => exact hz p
    | succ n => exact scan_pairs p _
private theorem scan_of_prefix {a b : List ℕ} {p} (h : a <+: b) (hs : scan p b) : scan p a := by
  obtain ⟨t,rfl⟩ := h
  induction a generalizing p with
  | nil => rfl
  | cons x a ih => simp only [List.cons_append, scan, Bool.and_eq_true] at hs ⊢; exact ⟨hs.1, ih hs.2⟩


-- Chunk maxima in Berera et al., Lemma 36 (without multiplicity).
private def Peak (w : List ℕ) (m : ℕ) := ∃ u, w = u ++ [m] ∧ ∀ x ∈ u, x ≤ m
private theorem pk_mem {w m} (h : Peak w m) : ∀ x ∈ w, x ≤ m := by
  obtain ⟨u,rfl,hu⟩ := h
  intro x hx; simp at hx; rcases hx with hx | rfl; exact hu _ hx; rfl
private theorem pk_app {u v : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) (hv : Peak v m) : Peak (u++v) m := by
  obtain ⟨t,rfl,ht⟩ := hv
  exact ⟨u++t, by simp, by intro x hx; exact (List.mem_append.mp hx).elim (hu x) (ht x)⟩
private theorem pairs_app (u v : List ℕ) : pairs (u++v) = pairs u ++ pairs v := by
  induction u with | nil => rfl | cons x xs ih => simp [pairs,ih]
private theorem pairs_le {u : List ℕ} {m} (hu : ∀ x ∈ u, x ≤ m) : ∀ x ∈ pairs u, x ≤ m+1 := by
  induction u with
  | nil => simp [pairs]
  | cons x xs ih => simp only [List.mem_cons, forall_eq_or_imp] at hu; simpa [pairs] using And.intro hu.1 (ih hu.2)
private theorem pk_pairs {u m} (h : Peak u m) : Peak (pairs u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨pairs v ++ [0], ?_, ?_⟩
  · simp [pairs_app,pairs]
  · intro x hx; simp at hx; rcases hx with hx | rfl; exact pairs_le hv _ hx; omega
private theorem pk_ruler (n) : Peak (ruler n) n := by
  induction n with | zero => exact ⟨[], rfl, by simp⟩ | succ n ih => exact pk_pairs ih
private theorem pk_lift {u m} (h : Peak u m) : Peak (liftLast u) (m+1) := by
  obtain ⟨v,rfl,hv⟩ := h
  refine ⟨v, ?_, fun x hx => Nat.le_succ_of_le (hv x hx)⟩
  exact List.modifyLast_concat _ _ _
private theorem pk_code {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (n) : Peak (positiveCode b n) (n+3) := by
  induction n with
  | zero =>
    have hh := pk_app hb (pk_ruler 3)
    apply pk_app _ hh
    intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact pk_mem hh _ hx
    · simp at hx; omega
  | succ n ih =>
    have hh := pk_app (pk_mem (pk_lift ih)) (pk_ruler (n+4))
    apply pk_app _ hh
    simp only [List.mem_append, forall_eq_or_imp, List.mem_cons,List.not_mem_nil, or_false]
    intro x hx
    rcases hx with hx | hx
    · exact pk_mem hh x (List.mem_append.mpr hx)
    · rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
private theorem pk_morph {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) (z n) : Peak (morph z b (n+1)) (n+4) := pk_pairs (pk_code hb n)
#print axioms pk_morph

private theorem lift_cat (u v : List ℕ) (h : v ≠ []) : liftLast (u ++ v) = u ++ liftLast v := List.modifyLast_append_of_right_ne_nil _ _ _ h
private theorem lift_pairs (w : List ℕ) : liftLast (pairs w) = pairs (liftLast w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton u x ih =>
    rw [pairs_app, lift_cat _ _ (by simp [pairs]), show liftLast (u ++ [x]) = u ++ [x+1] from List.modifyLast_concat _ _ _, pairs_app]; rfl
private theorem ruler_double (n : ℕ) : ruler (n+1) = ruler n ++ liftLast (ruler n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pairs (ruler (n+1)) = _
    conv_lhs => rw [ih, pairs_app, ← lift_pairs]
    rfl
private theorem ruler_ne (n : ℕ) : ruler n ≠ [] := by
  obtain ⟨t,h,_⟩ := pk_ruler n; simp [h]
private def big (b : List ℕ) (n : ℕ) := pairs (positiveCode b n)
private def center : List ℕ := [0,1,0,2,0,3,0,1,0,2]
private theorem big_step (b n) : big b (n+1) = (liftLast (big b n) ++ ruler (n+5)) ++ center ++ (liftLast (big b n) ++ ruler (n+5)) := by
  simp only [big, positiveCode,pairs_app, lift_pairs]; rfl
private def rot : List ℕ := [0,1,0,2,0,1]
-- The exact border shared by the raised chunk and the ruler block.
private theorem border_all {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ v) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ v := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

private theorem border_base (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [2,0,1,0,3]) 0) = u ++ v := by
  let b := d ++ [2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨(h ++ center) ++ pairs d, pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc]
private theorem ends_twice (p t : List ℕ) (h : t ≠ []) : EndsSq (p ++ t ++ t) := by
  refine ⟨t.length, by have := List.length_pos_iff.mpr h; omega, by simp; omega, ?_⟩
  simp only [List.length_append]
  rw [show p.length+t.length+t.length-t.length = (p++t).length by simp, List.drop_left,
    show p.length+t.length+t.length-2*t.length = p.length by omega, List.append_assoc,List.drop_left,List.take_left]
private theorem blocked_rot (d : List ℕ) (n : ℕ) : EndsSq ((liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) ++ rot) := by
  obtain ⟨u,v,hr,hb⟩ := border_all (border_base d) n
  rw [hr,hb]; simpa only [List.append_assoc] using ends_twice u (v++rot) (by simp [rot])
#print axioms blocked_rot
private theorem border_sharp {b : List ℕ} (h : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big b 0) = u ++ (2::v)) (n : ℕ) :
    ∃ u v, ruler (n+5) = rot ++ v ∧ liftLast (big b n) = u ++ (2::v) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    obtain ⟨u,v,hr,hb⟩ := ih
    let t := liftLast (ruler (n+5))
    refine ⟨((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ u, v ++ t, ?_, ?_⟩
    · rw [ruler_double (n+5)]; unfold t; conv_lhs => lhs; rw [hr]
      simp
    · rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
      conv_lhs => rhs; lhs; rw [hb]
      simp [t]

private theorem base_sharp (d : List ℕ) : ∃ u v, ruler 5 = rot ++ v ∧ liftLast (big (d ++ [1,2,0,1,0,3]) 0) = u ++ (2::v) := by
  let b := d ++ [1,2,0,1,0,3]
  let h := pairs b ++ ruler 4
  have e : big b 0 = (h ++ center) ++ h := by simp only [h,big,positiveCode,pairs_app]; rfl
  refine ⟨((h ++ center) ++ pairs d) ++ [0], pairs [2,0,1,0,3] ++ liftLast (ruler 4), by decide, ?_⟩
  change liftLast (big b 0) = _
  rw [e,lift_cat _ _ (by simp [h,ruler_ne]),show liftLast h = pairs b ++ liftLast (ruler 4) from lift_cat _ _ (ruler_ne _)]
  simp [b,pairs_app,List.append_assoc,pairs]
private theorem not_suffix (d : List ℕ) (n : ℕ) : ¬ ruler (n+5) <:+ liftLast (big (d++[1,2,0,1,0,3]) n) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  rintro ⟨p,he⟩
  rw [hr,hb] at he
  have e : (p ++ rot) ++ v = (u ++ [2]) ++ v := by simpa [List.append_assoc] using he
  have hh := congrArg List.getLast? (List.append_cancel_right e)
  simp [rot] at hh
#print axioms not_suffix

private def NoSq (w : List ℕ) := ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → False
private theorem cross37 {u v : List ℕ} (hu : NoSq u) (hv : NoSq v) {a p : ℕ}
    (hp : 0 < p) (hb : a+2*p ≤ (u++v).length)
    (h : ∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) : a < u.length ∧ u.length < a+2*p := by
  simp only [List.length_append] at hb
  constructor
  · by_contra! ha
    apply hv (a-u.length) p hp (by omega)
    intro i hi hj
    have e := h (u.length+i) (by omega) (by omega)
    rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
    simpa [Nat.add_assoc] using e
  · by_contra! ha
    apply hu a p hp ha
    intro i hi hj
    simpa only [List.getElem?_append_left (show i < u.length by omega),List.getElem?_append_left (show i+p < u.length by omega)] using h i hi hj
private theorem paired37 {w : List ℕ} {a p j : ℕ} (hp : 0 < p) (hj : a ≤ j) (hk : j < a+2*p)
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) :
    ∃ i, a ≤ i ∧ i < a+2*p ∧ (i+p=j ∨ j+p=i) ∧ w[i]? = w[j]? := by
  by_cases e : j < a+p
  · exact ⟨j+p,by omega,by omega,Or.inr rfl,(h j hj e).symm⟩
  · refine ⟨j-p,by omega,by omega,Or.inl (by omega),?_⟩
    simpa only [Nat.sub_add_cancel (show p ≤ j by omega)] using h (j-p) (by omega) (by omega)
private theorem marker_join {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (eu : u.length ≠ 0) (ev : v.length ≠ 0)
    (endU : (u++v)[u.length-1]? = some m)
    (onlyM : ∀ i, (u++v)[i]? = some m → i+1=u.length ∨ i+1=u.length+v.length)
    (hn : ¬ v <:+ u) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨j,hj,hk,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  have he := onlyM j (eq.trans endU)
  simp only [List.length_append] at hb
  have per : p=v.length := by omega
  have mid : a+p=u.length := by omega
  apply hn
  have aux : u.drop a = v := by
    apply List.ext_getElem?; intro i
    by_cases hi : i < p
    · have e := h (a+i) (by omega) (by omega)
      rw [List.getElem?_append_left (by omega),List.getElem?_append_right (by omega),show a+i+p-u.length=i by omega] at e
      simpa only [List.getElem?_drop] using e
    · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  exact aux ▸ List.drop_suffix a u

private def TopEnd (w : List ℕ) (m : ℕ) := ∃ t, w=t++[m] ∧ ∀ x ∈ t, x < m
private theorem top_at {w m} (h : TopEnd w m) : w[w.length-1]? = some m := by
  obtain ⟨t,rfl,_⟩ := h; simp
private theorem top_only {w m} (h : TopEnd w m) {i : ℕ} (e : w[i]? = some m) : i+1=w.length := by
  obtain ⟨t,rfl,ht⟩ := h
  by_cases hi : i<t.length
  · rw [List.getElem?_append_left hi] at e
    exact False.elim ((Nat.lt_irrefl _) (ht _ (List.mem_of_getElem? e)))
  · by_contra hn
    simp only [List.length_append,List.length_singleton] at hn
    rw [List.getElem?_eq_none (by simp; omega)] at e; contradiction
private theorem top_ruler (n : ℕ) : TopEnd (ruler n) n := by
  induction n with
  | zero => exact ⟨[],rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,ht,hh⟩ := ih
    rw [ruler_double,ht,show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    refine ⟨(t++[n])++t,by simp,?_⟩
    intro x hx; simp only [List.mem_append,List.mem_singleton] at hx
    rcases hx with (h|rfl)|h <;> first | omega | exact Nat.lt_succ_of_lt (hh _ h)
private theorem single_join {u v : List ℕ} {m} (hu : NoSq u) (hv : NoSq v) (top : TopEnd u m) (absent : m ∉ v) : NoSq (u++v) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hu hv hp hb h
  obtain ⟨i,_,_,dist,eq⟩ := paired37 (j:=u.length-1) hp (by omega) (by omega) h
  rw [List.getElem?_append_left (show u.length-1 < u.length by omega),top_at top] at eq
  by_cases hi : i<u.length
  · rw [List.getElem?_append_left hi] at eq; have := top_only top eq; omega
  · rw [List.getElem?_append_right (by omega)] at eq; exact absent (List.mem_of_getElem? eq)
private theorem raise_safe {t : List ℕ} {m : ℕ} (h : NoSq (t++[m])) (hn : m+1 ∉ t) : NoSq (t++[m+1]) := by
  intro a p hp hb eq
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ t.length
  · apply h a p hp (by simp; omega)
    intro i ha hi
    simpa only [List.getElem?_append_left (show i<t.length by omega),List.getElem?_append_left (show i+p<t.length by omega)] using eq i ha hi
  · have hh := eq (t.length-p) (by omega) (by omega)
    rw [show t.length-p+p=t.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at hh
    simp at hh; exact hn (List.mem_of_getElem? hh)
private theorem ruler_safe (n : ℕ) : NoSq (ruler n) := by
  induction n with
  | zero => intro a p hp hb; change a+2*p ≤ 1 at hb; omega
  | succ n ih =>
    rw [ruler_double]
    refine single_join ih ?_ (top_ruler n) ?_
    all_goals obtain ⟨t,ht,hh⟩ := top_ruler n; rw [ht, show liftLast (t++[n]) = t++[n+1] from List.modifyLast_concat _ _ _]
    · rw [ht] at ih; apply raise_safe ih; intro hm; have := hh _ hm; omega
    · simp; intro hm; exact (Nat.lt_irrefl _) (hh _ hm)

private theorem join_tops {u v : List ℕ} {m : ℕ} (hu : NoSq u) (hv : NoSq v)
    (ht : TopEnd u m) (hs : TopEnd v m) (hn : ¬ v <:+ u) : NoSq (u++v) := by
  have eu : u.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := ht; simp
  have ev : v.length ≠ 0 := by obtain ⟨t,rfl,_⟩ := hs; simp
  refine marker_join (m:=m) hu hv eu ev ?_ ?_ hn
  · rw [List.getElem?_append_left (by omega),top_at ht]
  · intro i hi; by_cases e : i < u.length
    · rw [List.getElem?_append_left e] at hi; exact Or.inl (top_only ht hi)
    · rw [List.getElem?_append_right (by omega)] at hi; have := top_only hs hi; right; omega
private theorem stepOne37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq ((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) := by
  refine join_tops ih (ruler_safe _) ?_ (top_ruler _) ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h; omega
    · have := ht x h; omega
  · obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
    rintro ⟨p,he⟩; rw [hr,hb] at he
    have e : (p ++ rot) ++ v = ((center ++ u) ++ [2]) ++ v := by simpa [List.append_assoc] using he
    have hh := congrArg List.getLast? (List.append_cancel_right e); simp [rot] at hh
#print axioms stepOne37

-- If the half contains the first marker, then it sees at least one of two
-- consecutive period-spaced disagreements straddling that marker.
private theorem two_defects {w : List ℕ} {a p j t : ℕ}
    (h : ∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?)
    (m1 : a ≤ j) (m2 : j < a+p) (before : t ≤ j) (after : j ≤ t+p)
    (d1 : w[t]? ≠ w[t+p]?) (d2 : w[t+p]? ≠ w[t+p+p]?) : False := by
  by_cases e : a ≤ t
  · exact d1 (h t e (by omega))
  · exact d2 (h (t+p) (by omega) (by omega))
private theorem extend37 {u v c : List ℕ} {m t : ℕ} (hs : NoSq (u++v)) (hc : NoSq c)
    (ht : TopEnd u m) (hv : TopEnd v m) (hn : m ∉ c)
    (before : t < u.length) (after : u.length ≤ t+v.length+1)
    (d1 : ((u++v)++c)[t]? ≠ ((u++v)++c)[t+v.length]?)
    (d2 : ((u++v)++c)[t+v.length]? ≠ ((u++v)++c)[t+v.length+v.length]?) : NoSq ((u++v)++c) := by
  intro a p hp hb h
  obtain ⟨hl,hr⟩ := cross37 hs hc hp hb h
  let b := (u++v).length-1
  have ve : 0 < v.length := by obtain ⟨q,rfl,_⟩ := hv; simp
  have be : b+1=u.length+v.length := by simp [b];omega
  have atb : ((u++v)++c)[b]? = some m := by
    rw [List.getElem?_append_left (by dsimp [b];omega),List.getElem?_append_right (by omega),show b-u.length=v.length-1 by omega,top_at hv]
  obtain ⟨i,ha,hi,dist,eq⟩ := paired37 (j:=b) hp (by dsimp [b];omega) (by dsimp [b];omega) h
  have em := eq.trans atb
  have ei : i < (u++v).length := by
    by_contra! e; rw [List.getElem?_append_right e] at em; exact hn (List.mem_of_getElem? em)
  rw [List.getElem?_append_left ei] at em
  by_cases e : i < u.length
  · rw [List.getElem?_append_left e] at em; have hm := top_only ht em
    have ep : p=v.length := by omega
    subst p
    apply two_defects (j:=i) h ha (by omega) (by omega) (by omega) d1 d2
  · rw [List.getElem?_append_right (by omega)] at em; have hm := top_only hv em; omega
#print axioms extend37

private theorem center_safe : NoSq center := by
  intro a p hp hb h
  change a+2*p ≤ 10 at hb
  have ha : a ≤ 8 := by omega
  have hp' : p ≤ 5 := by omega
  interval_cases a <;> interval_cases p <;> first | omega | exact absurd (h 0 (by decide) (by decide)) (by decide) | exact absurd (h 1 (by decide) (by decide)) (by decide) | exact absurd (h 2 (by decide) (by decide)) (by decide) | exact absurd (h 3 (by decide) (by decide)) (by decide) | exact absurd (h 4 (by decide) (by decide)) (by decide) | exact absurd (h 5 (by decide) (by decide)) (by decide) | exact absurd (h 6 (by decide) (by decide)) (by decide) | exact absurd (h 7 (by decide) (by decide)) (by decide) | exact absurd (h 8 (by decide) (by decide)) (by decide) | exact absurd (h 9 (by decide) (by decide)) (by decide) 

private theorem stepTwo37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (((center ++ liftLast (big (d++[1,2,0,1,0,3]) n)) ++ ruler (n+5)) ++ center) := by
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  refine extend37 (t:=(center++u).length) (stepOne37 d n hB ih) center_safe ?_ (top_ruler _) ?_ ?_ ?_ ?_ ?_
  · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big _ n = _ at e
    rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h <;> omega
    · have := ht x h <;> omega
  · simp [center] <;> omega
  · rw [hb]; simp <;> omega
  · rw [hb,hr]; simp [rot] <;> omega
  all_goals
    rw [hb,hr]
    let q := center++u
    have ep : (rot++v).length=6+v.length := by simp [rot] <;> omega
    have ea : center ++ (u ++ 2::v) = q ++ (2::v) := by simp [q]
    rw [ea,ep]
    have e0 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length]? = some 2 := by simp [List.getElem?_append_left,List.getElem?_append_right]
    have e1 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)]? = some 1 := by
      rw [List.getElem?_append_left (by simp [rot] <;> omega),List.getElem?_append_right (by simp <;> omega),show q.length+(6+v.length)-(q++2::v).length=5 by simp <;> omega,List.getElem?_append_left (by decide : 5 < rot.length)];rfl
    have e2 : (((q ++ 2::v) ++ (rot++v)) ++ center)[q.length+(6+v.length)+(6+v.length)]? = some 3 := by
      rw [List.getElem?_append_right (by simp [rot] <;> omega),show q.length+(6+v.length)+(6+v.length)-((q++2::v)++(rot++v)).length=5 by simp [rot] <;> omega];rfl
    first | rw [e0,e1]; decide | rw [e1,e2]; decide
#print axioms stepTwo37

-- For a truncated double, the only possible paired markers are adjacent.
private def BadPair (w : List ℕ) (j p : ℕ) := ∃ t z,
  t ≤ j ∧ j ≤ z ∧ z ≤ t+p ∧ w[t]? ≠ w[t+p]? ∧ w[z]? ≠ w[z+p]?
private theorem no_bad_half {w a p j} (h : ∀ i : ℕ, a ≤ i → i < a+p → (w : List ℕ)[i]? = w[i+p]?)
    (e : a ≤ j) (f : j < a+p) (q : BadPair w j p) : False := by
  obtain ⟨t,z,ht,hz,hp,d1,d2⟩ := q
  by_cases k : a ≤ t
  · exact d1 (h t k (by omega))
  · exact d2 (h z (by omega) (by omega))
private theorem three_markers {w : List ℕ} {j k l m : ℕ} (jk : j < k) (kl : k < l)
    (short : w.length < 2*(l-j))
    (marks : ∀ i, w[i]? = some m ↔ i=j ∨ i=k ∨ i=l)
    (def1 : BadPair w j (k-j)) (def2 : BadPair w k (l-k))
    (seg : ∀ a p, 0 < p → a+2*p ≤ w.length →
      (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m) : NoSq w := by
  intro a p hp hb h
  obtain ⟨i,ha,hi,hm⟩ := seg a p hp hb h
  obtain ⟨i',ha',hi',dist,eq⟩ := paired37 hp ha hi h
  have mm := (marks i').mp (eq.trans hm)
  have ii := (marks i).mp hm
  have f1 : p=k-j → a ≤ j → j < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def1
  have f2 : p=l-k → a ≤ k → k < a+p → False := by rintro rfl; exact fun e f => no_bad_half h e f def2
  rcases ii with he|he|he <;> rcases mm with he'|he'|he' <;> first | omega | (apply f1 <;> omega) | (apply f2 <;> omega)
#print axioms three_markers

private def Marked (w : List ℕ) (m : ℕ) := ∀ a p, 0 < p → a+2*p ≤ w.length →
  (∀ i, a ≤ i → i < a+p → w[i]? = w[i+p]?) → ∃ i, a ≤ i ∧ i < a+2*p ∧ w[i]? = some m
private theorem marked_sf {w m} (hs : NoSq w) : Marked w m := fun _ _ hp hb h => (hs _ _ hp hb h).elim
private theorem marked_cat {u v m} (hu : Marked u m) (hv : Marked v m)
    (endM : u[u.length-1]? = some m) : Marked (u++v) m := by
  intro a p hp hb h
  simp only [List.length_append] at hb
  by_cases hl : a+2*p ≤ u.length
  · obtain ⟨i,ha,hi,hm⟩ := hu a p hp hl (fun i e f => by simpa only [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)] using h i e f)
    exact ⟨i,ha,hi,by rw [List.getElem?_append_left (by omega),hm]⟩
  by_cases hr : u.length ≤ a
  · obtain ⟨i,ha,hi,hm⟩ := hv (a-u.length) p hp (by omega) (by
      intro j e f; have eq := h (u.length+j) (by omega) (by omega)
      rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at eq
      simpa [Nat.add_assoc] using eq)
    exact ⟨u.length+i,by omega,by omega,by simpa [List.getElem?_append_right] using hm⟩
  · exact ⟨u.length-1,by omega,by omega,by rw [List.getElem?_append_left (by omega),endM]⟩
private theorem noSq_prefix {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
  intro a p hp hb he; apply h a p hp (by simp; omega)
  intro i hi hj; rw [List.getElem?_append_left (show i<u.length by omega),List.getElem?_append_left (show i+p<u.length by omega)]; exact he i hi hj
#print axioms marked_cat

private theorem top_loc {w : List ℕ} {m i} (t : TopEnd w m) : w[i]? = some m ↔ i+1=w.length := by
  refine ⟨top_only t,fun e => ?_⟩; rw [show i=w.length-1 by omega];exact top_at t
private theorem last_cat_at {u v : List ℕ} {m} (hv : TopEnd v m) : (u++v)[(u++v).length-1]?=some m := by
  have e : 0<v.length := by obtain ⟨q,rfl,_⟩ := hv;simp
  rw [List.getElem?_append_right (by simp;omega), show (u++v).length-1-u.length=v.length-1 by simp;omega];exact top_at hv
private theorem triple_join {A B C : List ℕ} {m : ℕ} (a : NoSq A) (b : NoSq B) (c : NoSq C)
    (ta : TopEnd A m) (tb : TopEnd B m) (nc : m ∉ C) (len : C.length < B.length)
    (d1 : BadPair (((A++B)++A)++C) (A.length-1) B.length)
    (d2 : BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length) : NoSq (((A++B)++A)++C) := by
  have ea : 0<A.length := by obtain ⟨q,rfl,_⟩ := ta;simp
  have eb : 0<B.length := by omega
  let j:=A.length-1
  let k:=A.length+B.length-1
  let l:=A.length+B.length+A.length-1
  refine three_markers (m:=m) (j:=j) (k:=k) (l:=l) (by dsimp [j,k];omega) (by dsimp [k,l];omega) (by simp [j,l];omega) ?_ (by simpa only [show k-j=B.length by dsimp [j,k];omega] using d1) (by simpa only [show l-k=A.length by dsimp [k,l];omega] using d2) ?_
  · intro i; dsimp [j,k,l]
    by_cases h1 : i < ((A++B)++A).length
    · rw [List.getElem?_append_left h1];simp only [List.length_append] at h1
      by_cases h2 : i < (A++B).length
      · rw [List.getElem?_append_left h2];simp only [List.length_append] at h2
        by_cases h3 : i < A.length
        · rw [List.getElem?_append_left h3,top_loc ta];omega
        · rw [List.getElem?_append_right (by omega),top_loc tb];omega
      · rw [List.getElem?_append_right (by omega),top_loc ta];simp only [List.length_append] at *;omega
    · rw [List.getElem?_append_right (by omega)];simp only [List.length_append] at h1
      constructor
      · intro h;exact (nc (List.mem_of_getElem? h)).elim
      · omega
  · exact marked_cat (marked_cat (marked_cat (marked_sf a) (marked_sf b) (top_at ta)) (marked_sf a) (last_cat_at tb)) (marked_sf c) (last_cat_at ta)
#print axioms triple_join

private theorem pair_defects {A B C u v : List ℕ}
    (ha : A=(center++u)++2::v) (hb : B=rot++v) (hc : C[5]?=some 1) :
    BadPair (((A++B)++A)++C) (A.length-1) B.length ∧
    BadPair (((A++B)++A)++C) (A.length+B.length-1) A.length := by
  let w:=((A++B)++A)++C
  let a:=A.length
  let b:=B.length
  let t:=(center++u).length
  have al : a=t+1+v.length := by simp [a,t,ha] <;> omega
  have bl : b=6+v.length := by simp [b,hb,rot] <;> omega
  have tl : 10 ≤ t := by simp [t,center]
  have at0 : A[t]? = some 2 := by rw [ha,List.getElem?_append_right (show (center++u).length ≤ t from Nat.le_refl _ )];simp [t]
  have at5 : A[5]?=some 3 := by rw [ha,List.getElem?_append_left (by change 5<t <;> omega),List.getElem?_append_left (by decide : 5<center.length)];rfl
  have bt5 : B[5]?=some 1 := by rw [hb,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  have la : A.length=a := rfl
  have lb : B.length=b := rfl
  have w1 : w[t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by omega),at0]
  have w2 : w[a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by omega),show a+5-A.length=5 by omega,bt5]
  have w3 : w[a+b+5]?=some 3 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+5-(A++B).length=5 by simp [la,lb],at5]
  have w4 : w[a+b+t]?=some 2 := by
    unfold w; rw [List.getElem?_append_left (by simp [la,lb] <;> omega),List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+t-(A++B).length=t by simp [la,lb],at0]
  have w5 : w[a+b+a+5]?=some 1 := by
    unfold w; rw [List.getElem?_append_right (by simp [la,lb] <;> omega),show a+b+a+5-((A++B)++A).length=5 by simp [la,lb] <;> omega,hc]
  change BadPair w (a-1) b ∧ BadPair w (a+b-1) a
  constructor
  · refine ⟨t,a+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w1,show t+b=a+5 by omega,w2];decide
    · rw [w2,show a+5+b=a+b+5 by omega,w3];decide
  · refine ⟨a+5,a+b+5,by omega,by omega,by omega,?_,?_⟩
    · rw [w2,show a+5+a=a+b+t by omega,w4];decide
    · rw [w3,show a+b+5+a=a+b+a+5 by omega,w5];decide
#print axioms pair_defects

private theorem append_fresh37 {w : List ℕ} {x} (h : NoSq w) (hn : x ∉ w) : NoSq (w++[x]) := by
  intro a p hp hb he
  simp only [List.length_append,List.length_singleton] at hb
  by_cases e : a+2*p ≤ w.length
  · apply h a p hp e;intro i ha hi
    simpa only [List.getElem?_append_left (show i<w.length by omega),List.getElem?_append_left (show i+p<w.length by omega)] using he i ha hi
  · have eq := he (w.length-p) (by omega) (by omega)
    rw [show w.length-p+p=w.length by omega,List.getElem?_append_left (by omega),List.getElem?_append_right (by omega)] at eq
    simp at eq;exact hn (List.mem_of_getElem? eq)
private theorem ruler_len37 (n : ℕ) : 32 ≤ (ruler (n+5)).length := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,List.length_append];omega
private theorem induction37 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
    (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
    NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) (n+1))) := by
  let D:=d++[1,2,0,1,0,3]; let A:=center++liftLast (big D n);let B:=ruler (n+5)
  obtain ⟨u,v,hr,hb⟩ := border_sharp (base_sharp d) n
  have ha : A=(center++u)++2::v := by simp [A,D,hb]
  obtain ⟨preB,hc,ltc⟩ := top_ruler (n+5)
  change B=preB++[n+5] at hc
  have tc : TopEnd A (n+5) := by
    obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
    change big D n = _ at e
    unfold A;rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
    refine ⟨center++t, by simp, ?_⟩
    intro x hx; rcases List.mem_append.mp hx with h|h
    · simp [center] at h;omega
    · have := ht x h; omega
  have le : 5 < preB.length := by have hh := ruler_len37 n;change 32 ≤ B.length at hh;rw [hc,List.length_append,List.length_singleton] at hh;omega
  have fifth : preB[5]?=some 1 := by
    rw [← List.getElem?_append_left (l₂:=[n+5]) le,←hc];change (ruler (n+5))[5]? = _
    rw [hr,List.getElem?_append_left (by decide : 5<rot.length)];rfl
  obtain ⟨d1,d2⟩ := pair_defects ha hr fifth
  have sb : NoSq B := ruler_safe _
  have sc : NoSq preB := noSq_prefix (hc ▸ sb)
  have st := triple_join ih sb sc tc (top_ruler _) (fun h => (Nat.lt_irrefl _) (ltc _ h)) (show preB.length < B.length by simp [hc]) d1 d2
  have bound : ∀ x ∈ A, x ≤ n+5 := by obtain ⟨t,ht,hh⟩ := tc;rw [ht];intro x h;rcases List.mem_append.mp h with h|h;exact (hh x h).le;simpa using (List.mem_singleton.mp h).le
  have nb : n+6 ∉ B := by intro h;have := pk_mem (pk_ruler (n+5)) _ h;omega
  have na : n+6 ∉ A := fun h => by have := bound _ h;omega
  have nc : n+6 ∉ preB := fun h => by have := ltc _ h;omega
  change NoSq (((A++B)++A)++preB) at st
  have res := append_fresh37 st (x:=n+6) (by simpa [List.mem_append,na,nb,nc])
  change NoSq (center++liftLast (big D (n+1)))
  rw [big_step,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
  change NoSq (center ++ (((liftLast (big D n) ++ B) ++ center) ++ (liftLast (big D n) ++ liftLast B)))
  have el : liftLast B=preB++[n+6] := by rw [hc];exact List.modifyLast_concat _ _ _
  rw [el];simpa only [A,List.append_assoc] using res
#print axioms induction37

private theorem end_guard38 {u v : List ℕ} {m p₀ : ℕ}
 (hpre : ∀ a p : ℕ, 0 < p → a+2*p < (u++v).length → (∀ i, a ≤ i → i < a+p → (u++v)[i]? = (u++v)[i+p]?) → False)
 (hv : NoSq v) (cut : ℕ) (huv : u.length < v.length + 2*cut) (absent : ∀ i, i < u.length → u.length ≤ i+cut → u[i]? ≠ some m) (ht : v[v.length-1]? = some m)
 (hmark : ∀ i, v[i]? = some m → i+1=v.length ∨ i+1+p₀=v.length)
 (hshort : 2*p₀ ≤ v.length) : NoSq (u++v) := by
 intro a p hp hb hs
 by_cases endp : a+2*p = (u++v).length
 · simp only [List.length_append] at endp
   have hm := hs (a+p-1) (by omega) (by omega)
   have pos : v.length > 0 := by
     by_contra! e
     have el : v=[] := List.length_eq_zero_iff.mp (by omega)
     simp [el] at ht
   rw [List.getElem?_append_right (show u.length ≤ a+p-1+p by omega),show a+p-1+p-u.length=v.length-1 by omega,ht] at hm
   have rightp : u.length ≤ a+p-1 := by
     by_contra! hh
     rw [List.getElem?_append_left hh] at hm
     exact absent _ hh (by omega) hm
   rw [List.getElem?_append_right rightp] at hm
   obtain hh | hh := hmark _ hm
   · omega
   · have ep : p=p₀ := by omega
     apply hv (a-u.length) p hp (by omega)
     intro i hi hj
     have e:=hs (u.length+i) (by omega) (by omega)
     rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at e
     simpa [Nat.add_assoc] using e
 · exact hpre a p hp (by omega) hs

private theorem suffix38 {u v : List ℕ} (h : NoSq (u++v)) : NoSq v := by
 intro a p hp hb hs
 apply h (u.length+a) p hp (by simp;omega)
 intro i hi hj
 rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),show i+p-u.length=i-u.length+p by omega];apply hs <;> omega
private theorem unraise38 {q : List ℕ} {m : ℕ} (h : NoSq (q++[m+1])) :
 ∀ a p : ℕ, 0 < p → a+2*p < (q++[m]).length → (∀ i, a ≤ i → i < a+p → (q++[m])[i]? = (q++[m])[i+p]?) → False := by
 intro a p hp hb hs
 simp only [List.length_append,List.length_singleton] at hb
 apply noSq_prefix h a p hp (by omega)
 intro i hi hj
 simpa only [List.getElem?_append_left (show i<q.length by omega),List.getElem?_append_left (show i+p<q.length by omega)] using hs i hi hj
private theorem double38 {A B : List ℕ} {m : ℕ} (ta : TopEnd A m) (tb : TopEnd B m)
 (len : B.length ≤ A.length) (hm : m ∉ center) (hh : NoSq (A++B))
 (hr : NoSq (liftLast (((A++B)++center)++(A++B)))) : NoSq (((A++B)++center)++(A++B)) := by
 let H := A++B
 change NoSq ((H++center)++H)
 apply end_guard38 (m:=m) (p₀:=B.length) _ hh 10 (by simp [center,H];omega) _ (last_cat_at tb) _ (by simp [H];omega)
 · obtain ⟨b,eb,_⟩ := tb
   have eq : ((H++center)++H) = (((H++center)++A)++b)++[m] := by simp [H,eb]
   change NoSq (liftLast ((H++center)++H)) at hr
   rw [eq,show liftLast ((((H++center)++A)++b)++[m]) = (((H++center)++A)++b)++[m+1] from List.modifyLast_concat _ _ _] at hr
   rw [eq];exact unraise38 hr
 · intro i _ hi
   have le : H.length ≤ i := by simp only [List.length_append] at hi;change H.length+10 ≤ i+10 at hi;omega
   rw [List.getElem?_append_right le];intro e;exact hm (List.mem_of_getElem? e)
 · intro i e
   change (A++B)[i]? = _ at e
   simp only [H,List.length_append]
   by_cases e1 : i<A.length
   · rw [List.getElem?_append_left e1] at e;right;have := top_only ta e;omega
   · rw [List.getElem?_append_right (by omega)] at e;left;have := top_only tb e;omega
#print axioms double38

private theorem lift_len38 (w : List ℕ) : (liftLast w).length = w.length := by
 induction w using List.reverseRecOn with
 | nil => rfl
 | append_singleton u x => rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _];simp
private theorem ruler_le38 (b : List ℕ) (base : 32 ≤ (big b 0).length) (n : ℕ) :
 (ruler (n+5)).length ≤ (liftLast (big b n)).length := by
 induction n with
 | zero => rw [lift_len38];exact base
 | succ n ih => rw [show n+1+5=(n+5)+1 by omega,ruler_double,lift_len38,big_step];simp only [List.length_append,lift_len38];omega
private theorem unraisedSucc38 (d : List ℕ) (n : ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (ih : NoSq (center ++ liftLast (big (d++[1,2,0,1,0,3]) n))) :
 NoSq (big (d++[1,2,0,1,0,3]) (n+1)) := by
 let b := d++[1,2,0,1,0,3]
 have hs := suffix38 (induction37 d n hB ih)
 rw [big_step] at hs ⊢
 apply double38 (m:=n+5) _ (top_ruler _) (ruler_le38 b base n) (by simp [center]) _ hs
 · obtain ⟨t,e,ht⟩ := pk_pairs (pk_code hB n)
   change big _ n = _ at e
   rw [e,show liftLast (t++[n+3+1]) = t++[n+5] from List.modifyLast_concat _ _ _]
   exact ⟨t,rfl,fun x h => by have := ht x h;omega⟩
 · apply suffix38 (u:=center)
   simpa only [List.append_assoc] using stepOne37 d n hB ih
#print axioms unraisedSucc38


private theorem odd_guard39 {u : List ℕ} {m : ℕ} (hv : NoSq (u++[m])) (odd : u.length % 2 = 1)
 (hpre : NoSq ((2::u)++[m+1])) : NoSq (2::(u++[m])) := by
 intro a p hp hb hs
 by_cases e : a=0
 · subst a
   simp only [List.length_cons,List.length_append,List.length_singleton,List.length_nil,Nat.zero_add] at hb
   have lt : 2*p < ((2::u)++[m]).length := by simp;omega
   exact unraise38 hpre 0 p hp (by simpa using lt) hs
 · apply hv (a-1) p hp (by simp only [List.length_cons] at hb;omega)
   intro i hi hj
   have hh:=hs (i+1) (by omega) (by omega)
   simpa only [List.getElem?_cons_succ,show i+1+p=i+p+1 by omega] using hh
private theorem twoBig39 {b : List ℕ} (n : ℕ) (hb : ∀ x ∈ b, x ≤ 3)
 (hs : NoSq (big b n)) (raised : NoSq (center++liftLast (big b n))) : NoSq (2::big b n) := by
 obtain ⟨t,e,_⟩ := pk_pairs (pk_code hb n)
 change big b n = t++[n+3+1] at e
 have even (w : List ℕ) : (pairs w).length=2*w.length := by
   induction w with | nil => rfl | cons x xs ih => simp [pairs,ih];omega
 have he := even (positiveCode b n)
 change (big b n).length = _ at he
 rw [e,List.length_append,List.length_singleton] at he
 rw [e] at hs raised ⊢
 apply odd_guard39 hs (by omega)
 rw [show liftLast (t++[n+3+1]) = t++[n+3+1+1] from List.modifyLast_concat _ _ _] at raised
 exact suffix38 (u:=[0,1,0,2,0,3,0,1,0]) (by simpa [center] using raised)
private theorem grounded39 (w : List ℕ) (j : ℕ) : (pairs w)[j]? = some 1 → (pairs w)[j+1]? ≠ some 2 := by
 induction w generalizing j with
 | nil => simp [pairs]
 | cons x w ih => cases j with
                  | zero => simp [pairs]
                  | succ j => cases j with
                              | zero => cases w <;> simp [pairs]
                              | succ j => exact ih j
#print axioms twoBig39


private theorem stable39 {b : List ℕ} (hb : ∀ x ∈ b, x ≤ 3) {k i : ℕ} (base : k < (big b i).length) (n : ℕ) :
 (big b (i+n)).take k = (big b i).take k ∧ k < (big b (i+n)).length := by
 induction n with
 | zero => exact ⟨rfl,base⟩
 | succ n ih =>
   rw [show i+(n+1)=i+n+1 by omega,big_step]
   obtain ⟨t,et,_⟩ := pk_pairs (pk_code hb (i+n))
   change big b (i+n) = _ at et
   rw [et] at ih ⊢
   rw [show liftLast (t++[i+n+3+1]) = t++[i+n+3+1+1] from List.modifyLast_concat _ _ _]
   simp only [List.length_append,List.length_singleton] at ih ⊢
   constructor
   · rw [← ih.1];simp only [List.append_assoc];rw [List.take_append_of_le_length (by omega),List.take_append_of_le_length (by omega)]
   · omega
#print axioms stable39
private theorem left39 {q v : List ℕ} (hv : NoSq (2::v))
 (ground : ∀ j, v[j]? = some 1 → v[j+1]? ≠ some 2)
 (small : NoSq ((q++[1,2])++v.take (2*(q.length+2)))) : NoSq ((q++[1,2])++v) := by
 let z:=q++[1,2]
 have zl : z.length=q.length+2 := by simp [z]
 intro a p hp hb hs
 change a+2*p ≤ (z++v).length at hb
 change ∀ i, a ≤ i → i<a+p → (z++v)[i]?=(z++v)[i+p]? at hs
 simp only [List.length_append] at hb
 by_cases inside : q.length+1 ≤ a
 · have e : z++v = (q++[1])++(2::v) := by simp [z]
   rw [e] at hs
   apply hv (a-(q.length+1)) p hp (by simp;omega)
   intro j hj hk
   have hh:=hs ((q++[1]).length+j) (by simp;omega) (by simp;omega)
   rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega)] at hh
   simp only [List.length_append,List.length_singleton] at hh
   convert hh using 2 <;> omega
 by_cases sh : p ≤ z.length
 · change NoSq (z++v.take (2*(q.length+2))) at small
   apply small a p hp (by simp;omega)
   intro i hi hj
   have eq (j : ℕ) (h : j<a+2*p) : (z++v.take (2*(q.length+2)))[j]?=(z++v)[j]? := by
     by_cases c : j<z.length
     · rw [List.getElem?_append_left c,List.getElem?_append_left c]
     · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),List.getElem?_take_of_lt (by omega)]
   rw [eq i (by omega),eq (i+p) (by omega)];exact hs _ hi hj
 · have e1:=hs q.length (by omega) (by omega)
   have e2:=hs (q.length+1) (by omega) (by omega)
   rw [List.getElem?_append_left (l₁:=z) (by omega),List.getElem?_append_right (l₁:=z) (by omega)] at e1 e2
   have q1 : z[q.length]?=some 1 := by simp [z]
   have q2 : z[q.length+1]?=some 2 := by simp [z]
   apply ground (q.length+p-z.length) (e1.symm.trans q1)
   rw [show q.length+p-z.length+1=q.length+1+p-z.length by omega];exact e2.symm.trans q2

private theorem large39 (d q : List ℕ) (hB : ∀ x ∈ d++[1,2,0,1,0,3], x ≤ 3)
 (base : 32 ≤ (big (d++[1,2,0,1,0,3]) 0).length)
 (raised : ∀ n, NoSq (center++liftLast (big (d++[1,2,0,1,0,3]) n)))
 (len : 2*(q.length+2) < (big (d++[1,2,0,1,0,3]) 2).length)
 (finite : NoSq ((q++[1,2])++(big (d++[1,2,0,1,0,3]) 2).take (2*(q.length+2)))) (n : ℕ) :
 NoSq ((q++[1,2])++big (d++[1,2,0,1,0,3]) (2+n)) := by
 apply left39
 · apply twoBig39 _ hB _ (raised _)
   rw [show 2+n=(1+n)+1 by omega];exact unraisedSucc38 d _ hB base (raised _)
 · apply grounded39
 · rw [(stable39 hB len n).1];exact finite
#print axioms large39

private theorem prefix_two39 (b : List ℕ) :
    (big b 2).take ((big b 1).length+6) = liftLast (big b 1) ++ rot := by
  let u := liftLast (big b 1)
  have h : (big b 2) = u ++ (ruler 6 ++ (center ++ (u ++ ruler 6))) := by
    rw [big_step b 1]; simp only [u,List.append_assoc]
  rw [h, ← lift_len38 (big b 1)]
  change (u ++ _).take (u.length+6) = _
  rw [List.take_append]; simp only [Nat.add_sub_cancel_left]
  rw [List.take_of_length_le (by omega : u.length ≤ u.length+6)]
  have e : (ruler 6 ++ (center ++ (u ++ ruler 6))).take 6 = rot := by rfl
  rw [e]
#print axioms prefix_two39
private theorem lift_succ39 (b : List ℕ) (n : ℕ) :
    liftLast (big b (n+1)) = ((liftLast (big b n) ++ ruler (n+5)) ++ center) ++ (liftLast (big b n) ++ liftLast (ruler (n+5))) := by
  rw [big_step, lift_cat _ _ (by simp [ruler_ne]), lift_cat _ _ (ruler_ne _)]
private theorem lift_zero39 (b : List ℕ) :
    liftLast (big b 0) = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ liftLast (ruler 4)) := by
  have h : big b 0 = ((pairs b ++ ruler 4) ++ center) ++ (pairs b ++ ruler 4) := by
    simp only [big,positiveCode,pairs_app]; rfl
  rw [h,lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
#print axioms lift_succ39
#print axioms lift_zero39


-- Bit-parallel finite verification: mark every start with a mismatch within
-- a window of length p by a logarithmic sequence of shifts and unions.
private def spread37 (x : ℕ) : ℕ → ℕ → ℕ
  | 0, n => if n=0 then 0 else x
  | d+1, n => let z := spread37 x d (n/2); (z ||| (z >>> (n/2))) ||| (if n%2=1 then x >>> (n-1) else 0)
private theorem spread_sound {x : ℕ} (d n i : ℕ) (h : ∀ t, t<n → x.testBit (i+t) = false) :
    (spread37 x d n).testBit i = false := by
  induction d generalizing n i with
  | zero => by_cases e : n=0
            · simp [spread37,e]
            · simpa [spread37,e] using h 0 (by omega)
  | succ d ih =>
    simp only [spread37,Nat.testBit_or,Nat.testBit_shiftRight]
    rw [ih (n/2) i (by intro t ht;apply h;omega), ih (n/2) (n/2+i) (by
      intro t ht;rw [show n/2+i+t=i+(n/2+t) by omega];apply h;omega)]
    by_cases e : n%2=1
    · simp only [e,if_true,Nat.testBit_shiftRight,Bool.false_or];rw [Nat.add_comm];apply h;omega
    · simp [e]
#print axioms spread_sound
private def plane (k : ℕ) : List ℕ → ℕ
 | [] => 0
 | x::xs => 2*plane k xs + (if x.testBit k then 1 else 0)
private theorem plane_bit (k : ℕ) (w : List ℕ) (i : ℕ) :
 (plane k w).testBit i = (w[i]?.getD 0).testBit k := by
 induction w generalizing i with
 | nil => simp [plane]
 | cons x xs ih =>
   cases i with
   | zero => simp only [plane,Nat.testBit_zero,List.getElem?_cons_zero,Option.getD_some]; cases e : x.testBit k <;> simp [e]
   | succ i => simp only [plane,Nat.testBit_succ,List.getElem?_cons_succ]; rw [← ih]; congr 1; split <;> omega
private def diff37 (x p : ℕ) := x ^^^ (x >>> p)
private def mask37 (x y z p : ℕ) := diff37 x p ||| diff37 y p ||| diff37 z p
private def check37 (x y z len p : ℕ) : Bool :=
 let m := 2^(len-2*p+1)-1
 decide ((spread37 (mask37 x y z p) 12 p &&& m) = m)
private theorem finite_sound (w : List ℕ) (hc : ∀ p, 0 < p → 2*p ≤ w.length → check37 (plane 0 w) (plane 1 w) (plane 2 w) w.length p) :
 ∀ a p : ℕ, 0 < p → a+2*p ≤ w.length → (∀ i, a ≤ i → i < a+p → w[i]?=w[i+p]?) → False := by
 intro a p hp hb he
 have hm := of_decide_eq_true (hc p hp (by omega))
 have eq := congrArg (fun x : ℕ => x.testBit a) hm
 simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true (show a<w.length-2*p+1 by omega),Bool.and_true] at eq
 have h := spread_sound (x:=mask37 (plane 0 w) (plane 1 w) (plane 2 w) p) 12 p a (by
   intro t ht
   have hd (k : ℕ) : (diff37 (plane k w) p).testBit (a+t) = false := by
     simp only [diff37,Nat.testBit_xor,Nat.testBit_shiftRight,plane_bit,Nat.add_comm p (a+t),he (a+t) (by omega) (by omega),Bool.xor_self]
   simp [mask37,hd])
 simp [h] at eq
#print axioms finite_sound

set_option maxRecDepth 20000
set_option exponentiation.threshold 20000
set_option maxHeartbeats 4000000
private theorem plane_cat (k : ℕ) (u v : List ℕ) : plane k (u++v) = plane k u + 2^u.length*plane k v := by
 induction u with
 | nil => simp [plane]
 | cons a u ih => simp only [List.cons_append,plane,ih,List.length_cons,pow_succ];ring
private def t0x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t0xl : t0x.length = 26 := by decide
private theorem t0x0 : plane 0 t0x = 0x9444a2 := by decide
private theorem t0x1 : plane 1 t0x = 0x2229128 := by decide
private theorem t0x2 : plane 2 t0x = 0x0 := by decide
private def t1x : List ℕ := [0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t1xl : t1x.length = 25 := by decide
private theorem t1x0 : plane 0 t1x = 0x88a8a2 := by decide
private theorem t1x1 : plane 1 t1x = 0x522234 := by decide
private theorem t1x2 : plane 2 t1x = 0x0 := by decide
private def t2x : List ℕ := t0x ++ t1x
private theorem t2xl : t2x.length = 51 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x0 : plane 0 t2x = 0x222a2889444a2 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x1 : plane 1 t2x = 0x14888d2229128 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private theorem t2x2 : plane 2 t2x = 0x0 := by simp only [t2x,plane_cat,List.length_append,t0xl,t1xl,t0x0,t0x1,t0x2,t1x0,t1x1,t1x2] <;> decide
private def t3x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t3xl : t3x.length = 25 := by decide
private theorem t3x0 : plane 0 t3x = 0x1516889 := by decide
private theorem t3x1 : plane 1 t3x = 0x444522 := by decide
private theorem t3x2 : plane 2 t3x = 0x0 := by decide
private def t4x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1]
private theorem t4xl : t4x.length = 25 := by decide
private theorem t4x0 : plane 0 t4x = 0x1111288 := by decide
private theorem t4x1 : plane 1 t4x = 0x4a4452 := by decide
private theorem t4x2 : plane 2 t4x = 0x0 := by decide
private def t5x : List ℕ := t3x ++ t4x
private theorem t5xl : t5x.length = 50 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x0 : plane 0 t5x = 0x2222511516889 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x1 : plane 1 t5x = 0x9488a4444522 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private theorem t5x2 : plane 2 t5x = 0x0 := by simp only [t5x,plane_cat,List.length_append,t3xl,t4xl,t3x0,t3x1,t3x2,t4x0,t4x1,t4x2] <;> decide
private def t6x : List ℕ := t2x ++ t5x
private theorem t6xl : t6x.length = 101 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x0 : plane 0 t6x = 0x1111288a8b444a22a2889444a2 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x1 : plane 1 t6x = 0x4a445222229114888d2229128 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private theorem t6x2 : plane 2 t6x = 0x0 := by simp only [t6x,plane_cat,List.length_append,t2xl,t5xl,t2x0,t2x1,t2x2,t5x0,t5x1,t5x2] <;> decide
private def t7x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3]
private theorem t7xl : t7x.length = 26 := by decide
private theorem t7x0 : plane 0 t7x = 0x3128894 := by decide
private theorem t7x1 : plane 1 t7x = 0x2445222 := by decide
private theorem t7x2 : plane 2 t7x = 0x0 := by decide
private def t8x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t8xl : t8x.length = 25 := by decide
private theorem t8x0 : plane 0 t8x = 0x4a22a2 := by decide
private theorem t8x1 : plane 1 t8x = 0x1114888 := by decide
private theorem t8x2 : plane 2 t8x = 0x0 := by decide
private def t9x : List ℕ := t7x ++ t8x
private theorem t9xl : t9x.length = 51 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x0 : plane 0 t9x = 0x1288a8b128894 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x1 : plane 1 t9x = 0x4452222445222 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private theorem t9x2 : plane 2 t9x = 0x0 := by simp only [t9x,plane_cat,List.length_append,t7xl,t8xl,t7x0,t7x1,t7x2,t8x0,t8x1,t8x2] <;> decide
private def t10x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t10xl : t10x.length = 25 := by decide
private theorem t10x0 : plane 0 t10x = 0x4545a2 := by decide
private theorem t10x1 : plane 1 t10x = 0x911114 := by decide
private theorem t10x2 : plane 2 t10x = 0x0 := by decide
private def t11x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t11xl : t11x.length = 25 := by decide
private theorem t11x0 : plane 0 t11x = 0x151444a := by decide
private theorem t11x1 : plane 1 t11x = 0x446911 := by decide
private theorem t11x2 : plane 2 t11x = 0x0 := by decide
private def t12x : List ℕ := t10x ++ t11x
private theorem t12xl : t12x.length = 50 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x0 : plane 0 t12x = 0x2a288944545a2 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x1 : plane 1 t12x = 0x88d222911114 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private theorem t12x2 : plane 2 t12x = 0x0 := by simp only [t12x,plane_cat,List.length_append,t10xl,t11xl,t10x0,t10x1,t10x2,t11x0,t11x1,t11x2] <;> decide
private def t13x : List ℕ := t9x ++ t12x
private theorem t13xl : t13x.length = 101 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x0 : plane 0 t13x = 0x151444a22a2d11288a8b128894 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x1 : plane 1 t13x = 0x44691148888a4452222445222 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private theorem t13x2 : plane 2 t13x = 0x0 := by simp only [t13x,plane_cat,List.length_append,t9xl,t12xl,t9x0,t9x1,t9x2,t12x0,t12x1,t12x2] <;> decide
private def t14x : List ℕ := t6x ++ t13x
private theorem t14xl : t14x.length = 202 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x0 : plane 0 t14x = 0x2a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x1 : plane 1 t14x = 0x88d22291111488a444488a4444a445222229114888d2229128 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private theorem t14x2 : plane 2 t14x = 0x0 := by simp only [t14x,plane_cat,List.length_append,t6xl,t13xl,t6x0,t6x1,t6x2,t13x0,t13x1,t13x2] <;> decide
private def t15x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t15xl : t15x.length = 26 := by decide
private theorem t15x0 : plane 0 t15x = 0x2291288 := by decide
private theorem t15x1 : plane 1 t15x = 0x8a4452 := by decide
private theorem t15x2 : plane 2 t15x = 0x0 := by decide
private def t16x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t16xl : t16x.length = 25 := by decide
private theorem t16x0 : plane 0 t16x = 0x288a8a := by decide
private theorem t16x1 : plane 1 t16x = 0x8a28a2 := by decide
private theorem t16x2 : plane 2 t16x = 0x0 := by decide
private def t17x : List ℕ := t15x ++ t16x
private theorem t17xl : t17x.length = 51 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x0 : plane 0 t17x = 0xa22a2a291288 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x1 : plane 1 t17x = 0x228a2888a4452 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private theorem t17x2 : plane 2 t17x = 0x0 := by simp only [t17x,plane_cat,List.length_append,t15xl,t16xl,t15x0,t15x1,t15x2,t16x0,t16x1,t16x2] <;> decide
private def t18x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t18xl : t18x.length = 25 := by decide
private theorem t18x0 : plane 0 t18x = 0x511515 := by decide
private theorem t18x1 : plane 1 t18x = 0x8a5144 := by decide
private theorem t18x2 : plane 2 t18x = 0x0 := by decide
private def t19x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t19xl : t19x.length = 25 := by decide
private theorem t19x0 : plane 0 t19x = 0x1514511 := by decide
private theorem t19x1 : plane 1 t19x = 0x4468a4 := by decide
private theorem t19x2 : plane 2 t19x = 0x0 := by decide
private def t20x : List ℕ := t18x ++ t19x
private theorem t20xl : t20x.length = 50 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x0 : plane 0 t20x = 0x2a28a22511515 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x1 : plane 1 t20x = 0x88d1488a5144 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private theorem t20x2 : plane 2 t20x = 0x0 := by simp only [t20x,plane_cat,List.length_append,t18xl,t19xl,t18x0,t18x1,t18x2,t19x0,t19x1,t19x2] <;> decide
private def t21x : List ℕ := t17x ++ t20x
private theorem t21xl : t21x.length = 101 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x0 : plane 0 t21x = 0x1514511288a8a8a22a2a291288 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x1 : plane 1 t21x = 0x4468a44528a2228a2888a4452 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private theorem t21x2 : plane 2 t21x = 0x0 := by simp only [t21x,plane_cat,List.length_append,t17xl,t20xl,t17x0,t17x1,t17x2,t20x0,t20x1,t20x2] <;> decide
private def t22x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0]
private theorem t22xl : t22x.length = 25 := by decide
private theorem t22x0 : plane 0 t22x = 0xd11288 := by decide
private theorem t22x1 : plane 1 t22x = 0x8a4452 := by decide
private theorem t22x2 : plane 2 t22x = 0x0 := by decide
private def t23x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t23xl : t23x.length = 25 := by decide
private theorem t23x0 : plane 0 t23x = 0x251151 := by decide
private theorem t23x1 : plane 1 t23x = 0x88a444 := by decide
private theorem t23x2 : plane 2 t23x = 0x0 := by decide
private def t24x : List ℕ := t22x ++ t23x
private theorem t24xl : t24x.length = 50 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x0 : plane 0 t24x = 0x4a22a2d11288 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x1 : plane 1 t24x = 0x11148888a4452 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private theorem t24x2 : plane 2 t24x = 0x0 := by simp only [t24x,plane_cat,List.length_append,t22xl,t23xl,t22x0,t22x1,t22x2,t23x0,t23x1,t23x2] <;> decide
private def t25x : List ℕ := [1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1]
private theorem t25xl : t25x.length = 25 := by decide
private theorem t25x0 : plane 0 t25x = 0x1112911 := by decide
private theorem t25x1 : plane 1 t25x = 0xa4444a := by decide
private theorem t25x2 : plane 2 t25x = 0x0 := by decide
private def t26x : List ℕ := [0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2]
private theorem t26xl : t26x.length = 25 := by decide
private theorem t26x0 : plane 0 t26x = 0x8a8b12 := by decide
private theorem t26x1 : plane 1 t26x = 0x1222244 := by decide
private theorem t26x2 : plane 2 t26x = 0x0 := by decide
private def t27x : List ℕ := t25x ++ t26x
private theorem t27xl : t27x.length = 50 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x0 : plane 0 t27x = 0x1151625112911 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x1 : plane 1 t27x = 0x2444488a4444a := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private theorem t27x2 : plane 2 t27x = 0x0 := by simp only [t27x,plane_cat,List.length_append,t25xl,t26xl,t25x0,t25x1,t25x2,t26x0,t26x1,t26x2] <;> decide
private def t28x : List ℕ := t24x ++ t27x
private theorem t28xl : t28x.length = 100 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x0 : plane 0 t28x = 0x454589444a4444a22a2d11288 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x1 : plane 1 t28x = 0x91112229111291148888a4452 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private theorem t28x2 : plane 2 t28x = 0x0 := by simp only [t28x,plane_cat,List.length_append,t24xl,t27xl,t24x0,t24x1,t24x2,t27x0,t27x1,t27x2] <;> decide
private def t29x : List ℕ := t21x ++ t28x
private theorem t29xl : t29x.length = 201 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x0 : plane 0 t29x = 0x8a8b128894888944545a22511514511288a8a8a22a2a291288 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x1 : plane 1 t29x = 0x122224452222522291111488a44468a44528a2228a2888a4452 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private theorem t29x2 : plane 2 t29x = 0x0 := by simp only [t29x,plane_cat,List.length_append,t21xl,t28xl,t21x0,t21x1,t21x2,t28x0,t28x1,t28x2] <;> decide
private def t30x : List ℕ := t14x ++ t29x
private theorem t30xl : t30x.length = 403 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x0 : plane 0 t30x = 0x22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x1 : plane 1 t30x = 0x488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private theorem t30x2 : plane 2 t30x = 0x0 := by simp only [t30x,plane_cat,List.length_append,t14xl,t29xl,t14x0,t14x1,t14x2,t29x0,t29x1,t29x2] <;> decide
private def t31x : List ℕ := [0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t31xl : t31x.length = 26 := by decide
private theorem t31x0 : plane 0 t31x = 0x1168894 := by decide
private theorem t31x1 : plane 1 t31x = 0x445222 := by decide
private theorem t31x2 : plane 2 t31x = 0x0 := by decide
private def t32x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0]
private theorem t32xl : t32x.length = 25 := by decide
private theorem t32x0 : plane 0 t32x = 0x889445 := by decide
private theorem t32x1 : plane 1 t32x = 0xd22291 := by decide
private theorem t32x2 : plane 2 t32x = 0x0 := by decide
private def t33x : List ℕ := t31x ++ t32x
private theorem t33xl : t33x.length = 51 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x0 : plane 0 t33x = 0x2225115168894 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x1 : plane 1 t33x = 0x3488a44445222 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private theorem t33x2 : plane 2 t33x = 0x0 := by simp only [t33x,plane_cat,List.length_append,t31xl,t32xl,t31x0,t31x1,t31x2,t32x0,t32x1,t32x2] <;> decide
private def t34x : List ℕ := [1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t34xl : t34x.length = 25 := by decide
private theorem t34x0 : plane 0 t34x = 0x2a2a29 := by decide
private theorem t34x1 : plane 1 t34x = 0xa2888a := by decide
private theorem t34x2 : plane 2 t34x = 0x0 := by decide
private def t35x : List ℕ := t23x ++ t34x
private theorem t35xl : t35x.length = 50 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x0 : plane 0 t35x = 0x545452251151 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x1 : plane 1 t35x = 0x145111488a444 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private theorem t35x2 : plane 2 t35x = 0x0 := by simp only [t35x,plane_cat,List.length_append,t23xl,t34xl,t23x0,t23x1,t23x2,t34x0,t34x1,t34x2] <;> decide
private def t36x : List ℕ := t33x ++ t35x
private theorem t36xl : t36x.length = 101 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x0 : plane 0 t36x = 0x2a2a291288a8a225115168894 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x1 : plane 1 t36x = 0xa2888a4452223488a44445222 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private theorem t36x2 : plane 2 t36x = 0x0 := by simp only [t36x,plane_cat,List.length_append,t33xl,t35xl,t33x0,t33x1,t33x2,t35x0,t35x1,t35x2] <;> decide
private def t37x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t37xl : t37x.length = 26 := by decide
private theorem t37x0 : plane 0 t37x = 0x545451 := by decide
private theorem t37x1 : plane 1 t37x = 0x1451114 := by decide
private theorem t37x2 : plane 2 t37x = 0x0 := by decide
private def t38x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t38xl : t38x.length = 25 := by decide
private theorem t38x0 : plane 0 t38x = 0x8a2251 := by decide
private theorem t38x1 : plane 1 t38x = 0x23488a := by decide
private theorem t38x2 : plane 2 t38x = 0x0 := by decide
private def t39x : List ℕ := t37x ++ t38x
private theorem t39xl : t39x.length = 51 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x0 : plane 0 t39x = 0x2288944545451 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x1 : plane 1 t39x = 0x8d2229451114 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private theorem t39x2 : plane 2 t39x = 0x0 := by simp only [t39x,plane_cat,List.length_append,t37xl,t38xl,t37x0,t37x1,t37x2,t38x0,t38x1,t38x2] <;> decide
private def t40x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t40xl : t40x.length = 25 := by decide
private theorem t40x0 : plane 0 t40x = 0x889445 := by decide
private theorem t40x1 : plane 1 t40x = 0x522291 := by decide
private theorem t40x2 : plane 2 t40x = 0x0 := by decide
private def t41x : List ℕ := [1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t41xl : t41x.length = 25 := by decide
private theorem t41x0 : plane 0 t41x = 0x1288a8b := by decide
private theorem t41x1 : plane 1 t41x = 0x452222 := by decide
private theorem t41x2 : plane 2 t41x = 0x0 := by decide
private def t42x : List ℕ := t40x ++ t41x
private theorem t42xl : t42x.length = 50 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x0 : plane 0 t42x = 0x2511516889445 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x1 : plane 1 t42x = 0x8a4444522291 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private theorem t42x2 : plane 2 t42x = 0x0 := by simp only [t42x,plane_cat,List.length_append,t40xl,t41xl,t40x0,t40x1,t40x2,t41x0,t41x1,t41x2] <;> decide
private def t43x : List ℕ := t39x ++ t42x
private theorem t43xl : t43x.length = 101 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x0 : plane 0 t43x = 0x1288a8b444a22a288944545451 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x1 : plane 1 t43x = 0x45222229114888d2229451114 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private theorem t43x2 : plane 2 t43x = 0x0 := by simp only [t43x,plane_cat,List.length_append,t39xl,t42xl,t39x0,t39x1,t39x2,t42x0,t42x1,t42x2] <;> decide
private def t44x : List ℕ := t36x ++ t43x
private theorem t44xl : t44x.length = 202 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x0 : plane 0 t44x = 0x25115168894454511288a8a8a22a2a291288a8a225115168894 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x1 : plane 1 t44x = 0x8a444452229111a44528a2228a2888a4452223488a44445222 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private theorem t44x2 : plane 2 t44x = 0x0 := by simp only [t44x,plane_cat,List.length_append,t36xl,t43xl,t36x0,t36x1,t36x2,t43x0,t43x1,t43x2] <;> decide
private def t45x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t45xl : t45x.length = 26 := by decide
private theorem t45x0 : plane 0 t45x = 0x894888 := by decide
private theorem t45x1 : plane 1 t45x = 0x1222252 := by decide
private theorem t45x2 : plane 2 t45x = 0x0 := by decide
private def t46x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t46xl : t46x.length = 25 := by decide
private theorem t46x0 : plane 0 t46x = 0x2a2c4a := by decide
private theorem t46x1 : plane 1 t46x = 0x888911 := by decide
private theorem t46x2 : plane 2 t46x = 0x0 := by decide
private def t47x : List ℕ := t45x ++ t46x
private theorem t47xl : t47x.length = 51 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x0 : plane 0 t47x = 0xa8b128894888 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x1 : plane 1 t47x = 0x2222445222252 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private theorem t47x2 : plane 2 t47x = 0x0 := by simp only [t47x,plane_cat,List.length_append,t45xl,t46xl,t45x0,t45x1,t45x2,t46x0,t46x1,t46x2] <;> decide
private def t48x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]
private theorem t48xl : t48x.length = 25 := by decide
private theorem t48x0 : plane 0 t48x = 0x5a2251 := by decide
private theorem t48x1 : plane 1 t48x = 0x111488a := by decide
private theorem t48x2 : plane 2 t48x = 0x0 := by decide
private def t49x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t49xl : t49x.length = 25 := by decide
private theorem t49x0 : plane 0 t49x = 0x44a22a := by decide
private theorem t49x1 : plane 1 t49x = 0x911488 := by decide
private theorem t49x2 : plane 2 t49x = 0x0 := by decide
private def t50x : List ℕ := t48x ++ t49x
private theorem t50xl : t50x.length = 50 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x0 : plane 0 t50x = 0x8944545a2251 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x1 : plane 1 t50x = 0x122291111488a := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private theorem t50x2 : plane 2 t50x = 0x0 := by simp only [t50x,plane_cat,List.length_append,t48xl,t49xl,t48x0,t48x1,t48x2,t49x0,t49x1,t49x2] <;> decide
private def t51x : List ℕ := t47x ++ t50x
private theorem t51xl : t51x.length = 101 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x0 : plane 0 t51x = 0x44a22a2d11288a8b128894888 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x1 : plane 1 t51x = 0x91148888a4452222445222252 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private theorem t51x2 : plane 2 t51x = 0x0 := by simp only [t51x,plane_cat,List.length_append,t47xl,t50xl,t47x0,t47x1,t47x2,t50x0,t50x1,t50x2] <;> decide
private def t52x : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t52xl : t52x.length = 25 := by decide
private theorem t52x0 : plane 0 t52x = 0x1288a8a := by decide
private theorem t52x1 : plane 1 t52x = 0x452223 := by decide
private theorem t52x2 : plane 2 t52x = 0x0 := by decide
private def t53x : List ℕ := [0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3]
private theorem t53xl : t53x.length = 25 := by decide
private theorem t53x0 : plane 0 t53x = 0x1515148 := by decide
private theorem t53x1 : plane 1 t53x = 0x1144452 := by decide
private theorem t53x2 : plane 2 t53x = 0x0 := by decide
private def t54x : List ℕ := t52x ++ t53x
private theorem t54xl : t54x.length = 50 := by simp only [t54x,plane_cat,List.length_append,t52xl,t53xl,t52x0,t52x1,t52x2,t53x0,t53x1,t53x2] <;> decide
private theorem t54x0 : plane 0 t54x = 0x2a2a291288a8a := by simp only [t54x,plane_cat,List.length_append,t52xl,t53xl,t52x0,t52x1,t52x2,t53x0,t53x1,t53x2] <;> decide
private theorem t54x1 : plane 1 t54x = 0x22888a4452223 := by simp only [t54x,plane_cat,List.length_append,t52xl,t53xl,t52x0,t52x1,t52x2,t53x0,t53x1,t53x2] <;> decide
private theorem t54x2 : plane 2 t54x = 0x0 := by simp only [t54x,plane_cat,List.length_append,t52xl,t53xl,t52x0,t52x1,t52x2,t53x0,t53x1,t53x2] <;> decide
private def t55x : List ℕ := [0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t55xl : t55x.length = 25 := by decide
private theorem t55x0 : plane 0 t55x = 0xa2a288 := by decide
private theorem t55x1 : plane 1 t55x = 0x2888a2 := by decide
private theorem t55x2 : plane 2 t55x = 0x0 := by decide
private def t56x : List ℕ := [3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t56xl : t56x.length = 25 := by decide
private theorem t56x0 : plane 0 t56x = 0xa2a511 := by decide
private theorem t56x1 : plane 1 t56x = 0x8888a5 := by decide
private theorem t56x2 : plane 2 t56x = 0x0 := by decide
private def t57x : List ℕ := t55x ++ t56x
private theorem t57xl : t57x.length = 50 := by simp only [t57x,plane_cat,List.length_append,t55xl,t56xl,t55x0,t55x1,t55x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x0 : plane 0 t57x = 0x1454a22a2a288 := by simp only [t57x,plane_cat,List.length_append,t55xl,t56xl,t55x0,t55x1,t55x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x1 : plane 1 t57x = 0x111114a2888a2 := by simp only [t57x,plane_cat,List.length_append,t55xl,t56xl,t55x0,t55x1,t55x2,t56x0,t56x1,t56x2] <;> decide
private theorem t57x2 : plane 2 t57x = 0x0 := by simp only [t57x,plane_cat,List.length_append,t55xl,t56xl,t55x0,t55x1,t55x2,t56x0,t56x1,t56x2] <;> decide
private def t58x : List ℕ := t54x ++ t57x
private theorem t58xl : t58x.length = 100 := by simp only [t58x,plane_cat,List.length_append,t54xl,t57xl,t54x0,t54x1,t54x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x0 : plane 0 t58x = 0x515288a8a8a22a2a291288a8a := by simp only [t58x,plane_cat,List.length_append,t54xl,t57xl,t54x0,t54x1,t54x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x1 : plane 1 t58x = 0x4444528a2228a2888a4452223 := by simp only [t58x,plane_cat,List.length_append,t54xl,t57xl,t54x0,t54x1,t54x2,t57x0,t57x1,t57x2] <;> decide
private theorem t58x2 : plane 2 t58x = 0x0 := by simp only [t58x,plane_cat,List.length_append,t54xl,t57xl,t54x0,t54x1,t54x2,t57x0,t57x1,t57x2] <;> decide
private def t59x : List ℕ := t51x ++ t58x
private theorem t59xl : t59x.length = 201 := by simp only [t59x,plane_cat,List.length_append,t51xl,t58xl,t51x0,t51x1,t51x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x0 : plane 0 t59x = 0xa2a511515144545452251151444a22a2d11288a8b128894888 := by simp only [t59x,plane_cat,List.length_append,t51xl,t58xl,t51x0,t51x1,t51x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x1 : plane 1 t59x = 0x8888a514445145111488a444691148888a4452222445222252 := by simp only [t59x,plane_cat,List.length_append,t51xl,t58xl,t51x0,t51x1,t51x2,t58x0,t58x1,t58x2] <;> decide
private theorem t59x2 : plane 2 t59x = 0x0 := by simp only [t59x,plane_cat,List.length_append,t51xl,t58xl,t51x0,t51x1,t51x2,t58x0,t58x1,t58x2] <;> decide
private def t60x : List ℕ := t44x ++ t59x
private theorem t60xl : t60x.length = 403 := by simp only [t60x,plane_cat,List.length_append,t44xl,t59xl,t44x0,t44x1,t44x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x0 : plane 0 t60x = 0x28a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894 := by simp only [t60x,plane_cat,List.length_append,t44xl,t59xl,t44x0,t44x1,t44x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x1 : plane 1 t60x = 0x2222294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a44445222 := by simp only [t60x,plane_cat,List.length_append,t44xl,t59xl,t44x0,t44x1,t44x2,t59x0,t59x1,t59x2] <;> decide
private theorem t60x2 : plane 2 t60x = 0x0 := by simp only [t60x,plane_cat,List.length_append,t44xl,t59xl,t44x0,t44x1,t44x2,t59x0,t59x1,t59x2] <;> decide
private def t61x : List ℕ := t30x ++ t60x
private theorem t61xl : t61x.length = 806 := by simp only [t61x,plane_cat,List.length_append,t30xl,t60xl,t30x0,t30x1,t30x2,t60x0,t60x1,t60x2] <;> decide
private theorem t61x0 : plane 0 t61x = 0x1454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t61x,plane_cat,List.length_append,t30xl,t60xl,t30x0,t30x1,t30x2,t60x0,t60x1,t60x2] <;> decide
private theorem t61x1 : plane 1 t61x = 0x111114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t61x,plane_cat,List.length_append,t30xl,t60xl,t30x0,t30x1,t30x2,t60x0,t60x1,t60x2] <;> decide
private theorem t61x2 : plane 2 t61x = 0x0 := by simp only [t61x,plane_cat,List.length_append,t30xl,t60xl,t30x0,t30x1,t30x2,t60x0,t60x1,t60x2] <;> decide
private def t62x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0]
private theorem t62xl : t62x.length = 26 := by decide
private theorem t62x0 : plane 0 t62x = 0x1112889 := by decide
private theorem t62x1 : plane 1 t62x = 0x1a44522 := by decide
private theorem t62x2 : plane 2 t62x = 0x0 := by decide
private def t63x : List ℕ := t62x ++ t23x
private theorem t63xl : t63x.length = 51 := by simp only [t63x,plane_cat,List.length_append,t62xl,t23xl,t62x0,t62x1,t62x2,t23x0,t23x1,t23x2] <;> decide
private theorem t63x0 : plane 0 t63x = 0x944545112889 := by simp only [t63x,plane_cat,List.length_append,t62xl,t23xl,t62x0,t62x1,t62x2,t23x0,t23x1,t23x2] <;> decide
private theorem t63x1 : plane 1 t63x = 0x2229111a44522 := by simp only [t63x,plane_cat,List.length_append,t62xl,t23xl,t62x0,t62x1,t62x2,t23x0,t23x1,t23x2] <;> decide
private theorem t63x2 : plane 2 t63x = 0x0 := by simp only [t63x,plane_cat,List.length_append,t62xl,t23xl,t62x0,t62x1,t62x2,t23x0,t23x1,t23x2] <;> decide
private def t64x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t64xl : t64x.length = 25 := by decide
private theorem t64x0 : plane 0 t64x = 0x22a2d1 := by decide
private theorem t64x1 : plane 1 t64x = 0x148888a := by decide
private theorem t64x2 : plane 2 t64x = 0x0 := by decide
private def t65x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0]
private theorem t65xl : t65x.length = 25 := by decide
private theorem t65x0 : plane 0 t65x = 0x522225 := by decide
private theorem t65x1 : plane 1 t65x = 0x889488 := by decide
private theorem t65x2 : plane 2 t65x = 0x0 := by decide
private def t66x : List ℕ := t64x ++ t65x
private theorem t66xl : t66x.length = 50 := by simp only [t66x,plane_cat,List.length_append,t64xl,t65xl,t64x0,t64x1,t64x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x0 : plane 0 t66x = 0xa4444a22a2d1 := by simp only [t66x,plane_cat,List.length_append,t64xl,t65xl,t64x0,t64x1,t64x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x1 : plane 1 t66x = 0x111291148888a := by simp only [t66x,plane_cat,List.length_append,t64xl,t65xl,t64x0,t64x1,t64x2,t65x0,t65x1,t65x2] <;> decide
private theorem t66x2 : plane 2 t66x = 0x0 := by simp only [t66x,plane_cat,List.length_append,t64xl,t65xl,t64x0,t64x1,t64x2,t65x0,t65x1,t65x2] <;> decide
private def t67x : List ℕ := t63x ++ t66x
private theorem t67xl : t67x.length = 101 := by simp only [t67x,plane_cat,List.length_append,t63xl,t66xl,t63x0,t63x1,t63x2,t66x0,t66x1,t66x2] <;> decide
private theorem t67x0 : plane 0 t67x = 0x5222251151688944545112889 := by simp only [t67x,plane_cat,List.length_append,t63xl,t66xl,t63x0,t63x1,t63x2,t66x0,t66x1,t66x2] <;> decide
private theorem t67x1 : plane 1 t67x = 0x889488a444452229111a44522 := by simp only [t67x,plane_cat,List.length_append,t63xl,t66xl,t63x0,t63x1,t63x2,t66x0,t66x1,t66x2] <;> decide
private theorem t67x2 : plane 2 t67x = 0x0 := by simp only [t67x,plane_cat,List.length_append,t63xl,t66xl,t63x0,t63x1,t63x2,t66x0,t66x1,t66x2] <;> decide
private def t68x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t68xl : t68x.length = 26 := by decide
private theorem t68x0 : plane 0 t68x = 0x1162511 := by decide
private theorem t68x1 : plane 1 t68x = 0x4488a4 := by decide
private theorem t68x2 : plane 2 t68x = 0x0 := by decide
private def t69x : List ℕ := t68x ++ t40x
private theorem t69xl : t69x.length = 51 := by simp only [t69x,plane_cat,List.length_append,t68xl,t40xl,t68x0,t68x1,t68x2,t40x0,t40x1,t40x2] <;> decide
private theorem t69x0 : plane 0 t69x = 0x2225115162511 := by simp only [t69x,plane_cat,List.length_append,t68xl,t40xl,t68x0,t68x1,t68x2,t40x0,t40x1,t40x2] <;> decide
private theorem t69x1 : plane 1 t69x = 0x1488a444488a4 := by simp only [t69x,plane_cat,List.length_append,t68xl,t40xl,t68x0,t68x1,t68x2,t40x0,t40x1,t40x2] <;> decide
private theorem t69x2 : plane 2 t69x = 0x0 := by simp only [t69x,plane_cat,List.length_append,t68xl,t40xl,t68x0,t68x1,t68x2,t40x0,t40x1,t40x2] <;> decide
private def t70x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t70xl : t70x.length = 25 := by decide
private theorem t70x0 : plane 0 t70x = 0x22a288 := by decide
private theorem t70x1 : plane 1 t70x = 0x14888d2 := by decide
private theorem t70x2 : plane 2 t70x = 0x0 := by decide
private def t71x : List ℕ := t41x ++ t70x
private theorem t71xl : t71x.length = 50 := by simp only [t71x,plane_cat,List.length_append,t41xl,t70xl,t41x0,t41x1,t41x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x0 : plane 0 t71x = 0x454511288a8b := by simp only [t71x,plane_cat,List.length_append,t41xl,t70xl,t41x0,t41x1,t41x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x1 : plane 1 t71x = 0x29111a4452222 := by simp only [t71x,plane_cat,List.length_append,t41xl,t70xl,t41x0,t41x1,t41x2,t70x0,t70x1,t70x2] <;> decide
private theorem t71x2 : plane 2 t71x = 0x0 := by simp only [t71x,plane_cat,List.length_append,t41xl,t70xl,t41x0,t41x1,t41x2,t70x0,t70x1,t70x2] <;> decide
private def t72x : List ℕ := t69x ++ t71x
private theorem t72xl : t72x.length = 101 := by simp only [t72x,plane_cat,List.length_append,t69xl,t71xl,t69x0,t69x1,t69x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x0 : plane 0 t72x = 0x22a288944545a225115162511 := by simp only [t72x,plane_cat,List.length_append,t69xl,t71xl,t69x0,t69x1,t69x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x1 : plane 1 t72x = 0x14888d22291111488a444488a4 := by simp only [t72x,plane_cat,List.length_append,t69xl,t71xl,t69x0,t69x1,t69x2,t71x0,t71x1,t71x2] <;> decide
private theorem t72x2 : plane 2 t72x = 0x0 := by simp only [t72x,plane_cat,List.length_append,t69xl,t71xl,t69x0,t69x1,t69x2,t71x0,t71x1,t71x2] <;> decide
private def t73x : List ℕ := t67x ++ t72x
private theorem t73xl : t73x.length = 202 := by simp only [t73x,plane_cat,List.length_append,t67xl,t72xl,t67x0,t67x1,t67x2,t72x0,t72x1,t72x2] <;> decide
private theorem t73x0 : plane 0 t73x = 0x454511288a8b444a22a2c4a225222251151688944545112889 := by simp only [t73x,plane_cat,List.length_append,t67xl,t72xl,t67x0,t67x1,t67x2,t72x0,t72x1,t72x2] <;> decide
private theorem t73x1 : plane 1 t73x = 0x29111a44522222911488891148889488a444452229111a44522 := by simp only [t73x,plane_cat,List.length_append,t67xl,t72xl,t67x0,t67x1,t67x2,t72x0,t72x1,t72x2] <;> decide
private theorem t73x2 : plane 2 t73x = 0x0 := by simp only [t73x,plane_cat,List.length_append,t67xl,t72xl,t67x0,t67x1,t67x2,t72x0,t72x1,t72x2] <;> decide
private def t74x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t74xl : t74x.length = 26 := by decide
private theorem t74x0 : plane 0 t74x = 0x545225 := by decide
private theorem t74x1 : plane 1 t74x = 0x1111488 := by decide
private theorem t74x2 : plane 2 t74x = 0x0 := by decide
private def t75x : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t75xl : t75x.length = 25 := by decide
private theorem t75x0 : plane 0 t75x = 0x545115 := by decide
private theorem t75x1 : plane 1 t75x = 0x1111451 := by decide
private theorem t75x2 : plane 2 t75x = 0x0 := by decide
private def t76x : List ℕ := t74x ++ t75x
private theorem t76xl : t76x.length = 51 := by simp only [t76x,plane_cat,List.length_append,t74xl,t75xl,t74x0,t74x1,t74x2,t75x0,t75x1,t75x2] <;> decide
private theorem t76x0 : plane 0 t76x = 0x1514454545225 := by simp only [t76x,plane_cat,List.length_append,t74xl,t75xl,t74x0,t74x1,t74x2,t75x0,t75x1,t75x2] <;> decide
private theorem t76x1 : plane 1 t76x = 0x4445145111488 := by simp only [t76x,plane_cat,List.length_append,t74xl,t75xl,t74x0,t74x1,t74x2,t75x0,t75x1,t75x2] <;> decide
private theorem t76x2 : plane 2 t76x = 0x0 := by simp only [t76x,plane_cat,List.length_append,t74xl,t75xl,t74x0,t74x1,t74x2,t75x0,t75x1,t75x2] <;> decide
private def t77x : List ℕ := [0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t77xl : t77x.length = 25 := by decide
private theorem t77x0 : plane 0 t77x = 0x44a22a := by decide
private theorem t77x1 : plane 1 t77x = 0x9114a2 := by decide
private theorem t77x2 : plane 2 t77x = 0x0 := by decide
private def t78x : List ℕ := [2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t78xl : t78x.length = 25 := by decide
private theorem t78x0 : plane 0 t78x = 0x22a28a := by decide
private theorem t78x1 : plane 1 t78x = 0x14888d1 := by decide
private theorem t78x2 : plane 2 t78x = 0x0 := by decide
private def t79x : List ℕ := t77x ++ t78x
private theorem t79xl : t79x.length = 50 := by simp only [t79x,plane_cat,List.length_append,t77xl,t78xl,t77x0,t77x1,t77x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x0 : plane 0 t79x = 0x45451444a22a := by simp only [t79x,plane_cat,List.length_append,t77xl,t78xl,t77x0,t77x1,t77x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x1 : plane 1 t79x = 0x29111a29114a2 := by simp only [t79x,plane_cat,List.length_append,t77xl,t78xl,t77x0,t77x1,t77x2,t78x0,t78x1,t78x2] <;> decide
private theorem t79x2 : plane 2 t79x = 0x0 := by simp only [t79x,plane_cat,List.length_append,t77xl,t78xl,t77x0,t77x1,t77x2,t78x0,t78x1,t78x2] <;> decide
private def t80x : List ℕ := t76x ++ t79x
private theorem t80xl : t80x.length = 101 := by simp only [t80x,plane_cat,List.length_append,t76xl,t79xl,t76x0,t76x1,t76x2,t79x0,t79x1,t79x2] <;> decide
private theorem t80x0 : plane 0 t80x = 0x22a28a2251151514454545225 := by simp only [t80x,plane_cat,List.length_append,t76xl,t79xl,t76x0,t76x1,t76x2,t79x0,t79x1,t79x2] <;> decide
private theorem t80x1 : plane 1 t80x = 0x14888d1488a514445145111488 := by simp only [t80x,plane_cat,List.length_append,t76xl,t79xl,t76x0,t76x1,t76x2,t79x0,t79x1,t79x2] <;> decide
private theorem t80x2 : plane 2 t80x = 0x0 := by simp only [t80x,plane_cat,List.length_append,t76xl,t79xl,t76x0,t76x1,t76x2,t79x0,t79x1,t79x2] <;> decide
private def t81x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t81xl : t81x.length = 25 := by decide
private theorem t81x0 : plane 0 t81x = 0x145a225 := by decide
private theorem t81x1 : plane 1 t81x = 0x1111488 := by decide
private theorem t81x2 : plane 2 t81x = 0x0 := by decide
private def t82x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2]
private theorem t82xl : t82x.length = 25 := by decide
private theorem t82x0 : plane 0 t82x = 0x444a22 := by decide
private theorem t82x1 : plane 1 t82x = 0x1291148 := by decide
private theorem t82x2 : plane 2 t82x = 0x0 := by decide
private def t83x : List ℕ := t81x ++ t82x
private theorem t83xl : t83x.length = 50 := by simp only [t83x,plane_cat,List.length_append,t81xl,t82xl,t81x0,t81x1,t81x2,t82x0,t82x1,t82x2] <;> decide
private theorem t83x0 : plane 0 t83x = 0x88944545a225 := by simp only [t83x,plane_cat,List.length_append,t81xl,t82xl,t81x0,t81x1,t81x2,t82x0,t82x1,t82x2] <;> decide
private theorem t83x1 : plane 1 t83x = 0x2522291111488 := by simp only [t83x,plane_cat,List.length_append,t81xl,t82xl,t81x0,t81x1,t81x2,t82x0,t82x1,t82x2] <;> decide
private theorem t83x2 : plane 2 t83x = 0x0 := by simp only [t83x,plane_cat,List.length_append,t81xl,t82xl,t81x0,t81x1,t81x2,t82x0,t82x1,t82x2] <;> decide
private def t84x : List ℕ := [0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t84xl : t84x.length = 25 := by decide
private theorem t84x0 : plane 0 t84x = 0x4a2252 := by decide
private theorem t84x1 : plane 1 t84x = 0x1114888 := by decide
private theorem t84x2 : plane 2 t84x = 0x0 := by decide
private def t85x : List ℕ := [0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t85xl : t85x.length = 25 := by decide
private theorem t85x0 : plane 0 t85x = 0x511516 := by decide
private theorem t85x1 : plane 1 t85x = 0x8a4444 := by decide
private theorem t85x2 : plane 2 t85x = 0x0 := by decide
private def t86x : List ℕ := t84x ++ t85x
private theorem t86xl : t86x.length = 50 := by simp only [t86x,plane_cat,List.length_append,t84xl,t85xl,t84x0,t84x1,t84x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x0 : plane 0 t86x = 0xa22a2c4a2252 := by simp only [t86x,plane_cat,List.length_append,t84xl,t85xl,t84x0,t84x1,t84x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x1 : plane 1 t86x = 0x1148889114888 := by simp only [t86x,plane_cat,List.length_append,t84xl,t85xl,t84x0,t84x1,t84x2,t85x0,t85x1,t85x2] <;> decide
private theorem t86x2 : plane 2 t86x = 0x0 := by simp only [t86x,plane_cat,List.length_append,t84xl,t85xl,t84x0,t84x1,t84x2,t85x0,t85x1,t85x2] <;> decide
private def t87x : List ℕ := t83x ++ t86x
private theorem t87xl : t87x.length = 100 := by simp only [t87x,plane_cat,List.length_append,t83xl,t86xl,t83x0,t83x1,t83x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x0 : plane 0 t87x = 0x288a8b128894888944545a225 := by simp only [t87x,plane_cat,List.length_append,t83xl,t86xl,t83x0,t83x1,t83x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x1 : plane 1 t87x = 0x4522224452222522291111488 := by simp only [t87x,plane_cat,List.length_append,t83xl,t86xl,t83x0,t83x1,t83x2,t86x0,t86x1,t86x2] <;> decide
private theorem t87x2 : plane 2 t87x = 0x0 := by simp only [t87x,plane_cat,List.length_append,t83xl,t86xl,t83x0,t83x1,t83x2,t86x0,t86x1,t86x2] <;> decide
private def t88x : List ℕ := t80x ++ t87x
private theorem t88xl : t88x.length = 201 := by simp only [t88x,plane_cat,List.length_append,t80xl,t87xl,t80x0,t80x1,t80x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x0 : plane 0 t88x = 0x511516251129111288a8b444a22a28a2251151514454545225 := by simp only [t88x,plane_cat,List.length_append,t80xl,t87xl,t80x0,t80x1,t80x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x1 : plane 1 t88x = 0x8a444488a4444a445222229114888d1488a514445145111488 := by simp only [t88x,plane_cat,List.length_append,t80xl,t87xl,t80x0,t80x1,t80x2,t87x0,t87x1,t87x2] <;> decide
private theorem t88x2 : plane 2 t88x = 0x0 := by simp only [t88x,plane_cat,List.length_append,t80xl,t87xl,t80x0,t80x1,t80x2,t87x0,t87x1,t87x2] <;> decide
private def t89x : List ℕ := t73x ++ t88x
private theorem t89xl : t89x.length = 403 := by simp only [t89x,plane_cat,List.length_append,t73xl,t88xl,t73x0,t73x1,t73x2,t88x0,t88x1,t88x2] <;> decide
private theorem t89x0 : plane 0 t89x = 0x14454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889 := by simp only [t89x,plane_cat,List.length_append,t73xl,t88xl,t73x0,t73x1,t73x2,t88x0,t88x1,t88x2] <;> decide
private theorem t89x1 : plane 1 t89x = 0x2291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a44522 := by simp only [t89x,plane_cat,List.length_append,t73xl,t88xl,t73x0,t73x1,t73x2,t88x0,t88x1,t88x2] <;> decide
private theorem t89x2 : plane 2 t89x = 0x0 := by simp only [t89x,plane_cat,List.length_append,t73xl,t88xl,t73x0,t73x1,t73x2,t88x0,t88x1,t88x2] <;> decide
private def t90x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t90xl : t90x.length = 26 := by decide
private theorem t90x0 : plane 0 t90x = 0x22a2d11 := by decide
private theorem t90x1 : plane 1 t90x = 0x8888a4 := by decide
private theorem t90x2 : plane 2 t90x = 0x0 := by decide
private def t91x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t91xl : t91x.length = 25 := by decide
private theorem t91x0 : plane 0 t91x = 0x1451128 := by decide
private theorem t91x1 : plane 1 t91x = 0x111a445 := by decide
private theorem t91x2 : plane 2 t91x = 0x0 := by decide
private def t92x : List ℕ := t90x ++ t91x
private theorem t92xl : t92x.length = 51 := by simp only [t92x,plane_cat,List.length_append,t90xl,t91xl,t90x0,t90x1,t90x2,t91x0,t91x1,t91x2] <;> decide
private theorem t92x0 : plane 0 t92x = 0x51444a22a2d11 := by simp only [t92x,plane_cat,List.length_append,t90xl,t91xl,t90x0,t90x1,t90x2,t91x0,t91x1,t91x2] <;> decide
private theorem t92x1 : plane 1 t92x = 0x44691148888a4 := by simp only [t92x,plane_cat,List.length_append,t90xl,t91xl,t90x0,t90x1,t90x2,t91x0,t91x1,t91x2] <;> decide
private theorem t92x2 : plane 2 t92x = 0x0 := by simp only [t92x,plane_cat,List.length_append,t90xl,t91xl,t90x0,t90x1,t90x2,t91x0,t91x1,t91x2] <;> decide
private def t93x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0]
private theorem t93xl : t93x.length = 25 := by decide
private theorem t93x0 : plane 0 t93x = 0xa44a22 := by decide
private theorem t93x1 : plane 1 t93x = 0x291148 := by decide
private theorem t93x2 : plane 2 t93x = 0x0 := by decide
private def t94x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t94xl : t94x.length = 25 := by decide
private theorem t94x0 : plane 0 t94x = 0x1445454 := by decide
private theorem t94x1 : plane 1 t94x = 0x514511 := by decide
private theorem t94x2 : plane 2 t94x = 0x0 := by decide
private def t95x : List ℕ := t93x ++ t94x
private theorem t95xl : t95x.length = 50 := by simp only [t95x,plane_cat,List.length_append,t93xl,t94xl,t93x0,t93x1,t93x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x0 : plane 0 t95x = 0x288a8a8a44a22 := by simp only [t95x,plane_cat,List.length_append,t93xl,t94xl,t93x0,t93x1,t93x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x1 : plane 1 t95x = 0xa28a22291148 := by simp only [t95x,plane_cat,List.length_append,t93xl,t94xl,t93x0,t93x1,t93x2,t94x0,t94x1,t94x2] <;> decide
private theorem t95x2 : plane 2 t95x = 0x0 := by simp only [t95x,plane_cat,List.length_append,t93xl,t94xl,t93x0,t93x1,t93x2,t94x0,t94x1,t94x2] <;> decide
private def t96x : List ℕ := t92x ++ t95x
private theorem t96xl : t96x.length = 101 := by simp only [t96x,plane_cat,List.length_append,t92xl,t95xl,t92x0,t92x1,t92x2,t95x0,t95x1,t95x2] <;> decide
private theorem t96x0 : plane 0 t96x = 0x144545452251151444a22a2d11 := by simp only [t96x,plane_cat,List.length_append,t92xl,t95xl,t92x0,t92x1,t92x2,t95x0,t95x1,t95x2] <;> decide
private theorem t96x1 : plane 1 t96x = 0x5145111488a444691148888a4 := by simp only [t96x,plane_cat,List.length_append,t92xl,t95xl,t92x0,t92x1,t92x2,t95x0,t95x1,t95x2] <;> decide
private theorem t96x2 : plane 2 t96x = 0x0 := by simp only [t96x,plane_cat,List.length_append,t92xl,t95xl,t92x0,t92x1,t92x2,t95x0,t95x1,t95x2] <;> decide
private def t97x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t97xl : t97x.length = 26 := by decide
private theorem t97x0 : plane 0 t97x = 0x288a8a8 := by decide
private theorem t97x1 : plane 1 t97x = 0x528a22 := by decide
private theorem t97x2 : plane 2 t97x = 0x0 := by decide
private def t98x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t98xl : t98x.length = 25 := by decide
private theorem t98x0 : plane 0 t98x = 0x1151444 := by decide
private theorem t98x1 : plane 1 t98x = 0x444691 := by decide
private theorem t98x2 : plane 2 t98x = 0x0 := by decide
private def t99x : List ℕ := t97x ++ t98x
private theorem t99xl : t99x.length = 51 := by simp only [t99x,plane_cat,List.length_append,t97xl,t98xl,t97x0,t97x1,t97x2,t98x0,t98x1,t98x2] <;> decide
private theorem t99x0 : plane 0 t99x = 0x454511288a8a8 := by simp only [t99x,plane_cat,List.length_append,t97xl,t98xl,t97x0,t97x1,t97x2,t98x0,t98x1,t98x2] <;> decide
private theorem t99x1 : plane 1 t99x = 0x1111a44528a22 := by simp only [t99x,plane_cat,List.length_append,t97xl,t98xl,t97x0,t97x1,t97x2,t98x0,t98x1,t98x2] <;> decide
private theorem t99x2 : plane 2 t99x = 0x0 := by simp only [t99x,plane_cat,List.length_append,t97xl,t98xl,t97x0,t97x1,t97x2,t98x0,t98x1,t98x2] <;> decide
private def t100x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]
private theorem t100xl : t100x.length = 25 := by decide
private theorem t100x0 : plane 0 t100x = 0x2d1128 := by decide
private theorem t100x1 : plane 1 t100x = 0x88a445 := by decide
private theorem t100x2 : plane 2 t100x = 0x0 := by decide
private def t101x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2]
private theorem t101xl : t101x.length = 25 := by decide
private theorem t101x0 : plane 0 t101x = 0x225115 := by decide
private theorem t101x1 : plane 1 t101x = 0x1488a44 := by decide
private theorem t101x2 : plane 2 t101x = 0x0 := by decide
private def t102x : List ℕ := t100x ++ t101x
private theorem t102xl : t102x.length = 50 := by simp only [t102x,plane_cat,List.length_append,t100xl,t101xl,t100x0,t100x1,t100x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x0 : plane 0 t102x = 0x44a22a2d1128 := by simp only [t102x,plane_cat,List.length_append,t100xl,t101xl,t100x0,t100x1,t100x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x1 : plane 1 t102x = 0x291148888a445 := by simp only [t102x,plane_cat,List.length_append,t100xl,t101xl,t100x0,t100x1,t100x2,t101x0,t101x1,t101x2] <;> decide
private theorem t102x2 : plane 2 t102x = 0x0 := by simp only [t102x,plane_cat,List.length_append,t100xl,t101xl,t100x0,t100x1,t100x2,t101x0,t101x1,t101x2] <;> decide
private def t103x : List ℕ := t99x ++ t102x
private theorem t103xl : t103x.length = 101 := by simp only [t103x,plane_cat,List.length_append,t99xl,t102xl,t99x0,t99x1,t99x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x0 : plane 0 t103x = 0x225115168894454511288a8a8 := by simp only [t103x,plane_cat,List.length_append,t99xl,t102xl,t99x0,t99x1,t99x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x1 : plane 1 t103x = 0x1488a444452229111a44528a22 := by simp only [t103x,plane_cat,List.length_append,t99xl,t102xl,t99x0,t99x1,t99x2,t102x0,t102x1,t102x2] <;> decide
private theorem t103x2 : plane 2 t103x = 0x0 := by simp only [t103x,plane_cat,List.length_append,t99xl,t102xl,t99x0,t99x1,t99x2,t102x0,t102x1,t102x2] <;> decide
private def t104x : List ℕ := t96x ++ t103x
private theorem t104xl : t104x.length = 202 := by simp only [t104x,plane_cat,List.length_append,t96xl,t103xl,t96x0,t96x1,t96x2,t103x0,t103x1,t103x2] <;> decide
private theorem t104x0 : plane 0 t104x = 0x44a22a2d11288a8a22511515144545452251151444a22a2d11 := by simp only [t104x,plane_cat,List.length_append,t96xl,t103xl,t96x0,t96x1,t96x2,t103x0,t103x1,t103x2] <;> decide
private theorem t104x1 : plane 1 t104x = 0x291148888a4452223488a514445145111488a444691148888a4 := by simp only [t104x,plane_cat,List.length_append,t96xl,t103xl,t96x0,t96x1,t96x2,t103x0,t103x1,t103x2] <;> decide
private theorem t104x2 : plane 2 t104x = 0x0 := by simp only [t104x,plane_cat,List.length_append,t96xl,t103xl,t96x0,t96x1,t96x2,t103x0,t103x1,t103x2] <;> decide
private def t105x : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t105xl : t105x.length = 26 := by decide
private theorem t105x0 : plane 0 t105x = 0x2511291 := by decide
private theorem t105x1 : plane 1 t105x = 0x8a4444 := by decide
private theorem t105x2 : plane 2 t105x = 0x0 := by decide
private def t106x : List ℕ := [0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t106xl : t106x.length = 25 := by decide
private theorem t106x0 : plane 0 t106x = 0x1445458 := by decide
private theorem t106x1 : plane 1 t106x = 0x291112 := by decide
private theorem t106x2 : plane 2 t106x = 0x0 := by decide
private def t107x : List ℕ := t105x ++ t106x
private theorem t107xl : t107x.length = 51 := by simp only [t107x,plane_cat,List.length_append,t105xl,t106xl,t105x0,t105x1,t105x2,t106x0,t106x1,t106x2] <;> decide
private theorem t107x0 : plane 0 t107x = 0x5115162511291 := by simp only [t107x,plane_cat,List.length_append,t105xl,t106xl,t105x0,t105x1,t105x2,t106x0,t106x1,t106x2] <;> decide
private theorem t107x1 : plane 1 t107x = 0xa444488a4444 := by simp only [t107x,plane_cat,List.length_append,t105xl,t106xl,t105x0,t105x1,t105x2,t106x0,t106x1,t106x2] <;> decide
private theorem t107x2 : plane 2 t107x = 0x0 := by simp only [t107x,plane_cat,List.length_append,t105xl,t106xl,t105x0,t105x1,t105x2,t106x0,t106x1,t106x2] <;> decide
private def t108x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t108xl : t108x.length = 25 := by decide
private theorem t108x0 : plane 0 t108x = 0xa8b444 := by decide
private theorem t108x1 : plane 1 t108x = 0x222291 := by decide
private theorem t108x2 : plane 2 t108x = 0x0 := by decide
private def t109x : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0]
private theorem t109xl : t109x.length = 25 := by decide
private theorem t109x0 : plane 0 t109x = 0x288944 := by decide
private theorem t109x1 : plane 1 t109x = 0x8d2229 := by decide
private theorem t109x2 : plane 2 t109x = 0x0 := by decide
private def t110x : List ℕ := t108x ++ t109x
private theorem t110xl : t110x.length = 50 := by simp only [t110x,plane_cat,List.length_append,t108xl,t109xl,t108x0,t108x1,t108x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x0 : plane 0 t110x = 0x511288a8b444 := by simp only [t110x,plane_cat,List.length_append,t108xl,t109xl,t108x0,t108x1,t108x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x1 : plane 1 t110x = 0x11a4452222291 := by simp only [t110x,plane_cat,List.length_append,t108xl,t109xl,t108x0,t108x1,t108x2,t109x0,t109x1,t109x2] <;> decide
private theorem t110x2 : plane 2 t110x = 0x0 := by simp only [t110x,plane_cat,List.length_append,t108xl,t109xl,t108x0,t108x1,t108x2,t109x0,t109x1,t109x2] <;> decide
private def t111x : List ℕ := t107x ++ t110x
private theorem t111xl : t111x.length = 101 := by simp only [t111x,plane_cat,List.length_append,t107xl,t110xl,t107x0,t107x1,t107x2,t110x0,t110x1,t110x2] <;> decide
private theorem t111x0 : plane 0 t111x = 0x288944545a225115162511291 := by simp only [t111x,plane_cat,List.length_append,t107xl,t110xl,t107x0,t107x1,t107x2,t110x0,t110x1,t110x2] <;> decide
private theorem t111x1 : plane 1 t111x = 0x8d22291111488a444488a4444 := by simp only [t111x,plane_cat,List.length_append,t107xl,t110xl,t107x0,t107x1,t107x2,t110x0,t110x1,t110x2] <;> decide
private theorem t111x2 : plane 2 t111x = 0x0 := by simp only [t111x,plane_cat,List.length_append,t107xl,t110xl,t107x0,t107x1,t107x2,t110x0,t110x1,t110x2] <;> decide
private def t112x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3]
private theorem t112xl : t112x.length = 25 := by decide
private theorem t112x0 : plane 0 t112x = 0x1225115 := by decide
private theorem t112x1 : plane 1 t112x = 0x1488a44 := by decide
private theorem t112x2 : plane 2 t112x = 0x0 := by decide
private def t113x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t113xl : t113x.length = 25 := by decide
private theorem t113x0 : plane 0 t113x = 0x22a2a2 := by decide
private theorem t113x1 : plane 1 t113x = 0x8a2888 := by decide
private theorem t113x2 : plane 2 t113x = 0x0 := by decide
private def t114x : List ℕ := t112x ++ t113x
private theorem t114xl : t114x.length = 50 := by simp only [t114x,plane_cat,List.length_append,t112xl,t113xl,t112x0,t112x1,t112x2,t113x0,t113x1,t113x2] <;> decide
private theorem t114x0 : plane 0 t114x = 0x454545225115 := by simp only [t114x,plane_cat,List.length_append,t112xl,t113xl,t112x0,t112x1,t112x2,t113x0,t113x1,t113x2] <;> decide
private theorem t114x1 : plane 1 t114x = 0x1145111488a44 := by simp only [t114x,plane_cat,List.length_append,t112xl,t113xl,t112x0,t112x1,t112x2,t113x0,t113x1,t113x2] <;> decide
private theorem t114x2 : plane 2 t114x = 0x0 := by simp only [t114x,plane_cat,List.length_append,t112xl,t113xl,t112x0,t112x1,t112x2,t113x0,t113x1,t113x2] <;> decide
private def t115x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0]
private theorem t115xl : t115x.length = 25 := by decide
private theorem t115x0 : plane 0 t115x = 0x454545 := by decide
private theorem t115x1 : plane 1 t115x = 0x945111 := by decide
private theorem t115x2 : plane 2 t115x = 0x0 := by decide
private def t116x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem t116xl : t116x.length = 25 := by decide
private theorem t116x0 : plane 0 t116x = 0x45454a := by decide
private theorem t116x1 : plane 1 t116x = 0x1145111 := by decide
private theorem t116x2 : plane 2 t116x = 0x0 := by decide
private def t117x : List ℕ := t115x ++ t116x
private theorem t117xl : t117x.length = 50 := by simp only [t117x,plane_cat,List.length_append,t115xl,t116xl,t115x0,t115x1,t115x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x0 : plane 0 t117x = 0x8a8a94454545 := by simp only [t117x,plane_cat,List.length_append,t115xl,t116xl,t115x0,t115x1,t115x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x1 : plane 1 t117x = 0x228a222945111 := by simp only [t117x,plane_cat,List.length_append,t115xl,t116xl,t115x0,t115x1,t115x2,t116x0,t116x1,t116x2] <;> decide
private theorem t117x2 : plane 2 t117x = 0x0 := by simp only [t117x,plane_cat,List.length_append,t115xl,t116xl,t115x0,t115x1,t115x2,t116x0,t116x1,t116x2] <;> decide
private def t118x : List ℕ := t114x ++ t117x
private theorem t118xl : t118x.length = 100 := by simp only [t118x,plane_cat,List.length_append,t114xl,t117xl,t114x0,t114x1,t114x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x0 : plane 0 t118x = 0x22a2a51151514454545225115 := by simp only [t118x,plane_cat,List.length_append,t114xl,t117xl,t114x0,t114x1,t114x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x1 : plane 1 t118x = 0x8a2888a514445145111488a44 := by simp only [t118x,plane_cat,List.length_append,t114xl,t117xl,t114x0,t114x1,t114x2,t117x0,t117x1,t117x2] <;> decide
private theorem t118x2 : plane 2 t118x = 0x0 := by simp only [t118x,plane_cat,List.length_append,t114xl,t117xl,t114x0,t114x1,t114x2,t117x0,t117x1,t117x2] <;> decide
private def t119x : List ℕ := t111x ++ t118x
private theorem t119xl : t119x.length = 201 := by simp only [t119x,plane_cat,List.length_append,t111xl,t118xl,t111x0,t111x1,t111x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x0 : plane 0 t119x = 0x45454a22a2a288a8a8a44a22a288944545a225115162511291 := by simp only [t119x,plane_cat,List.length_append,t111xl,t118xl,t111x0,t111x1,t111x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x1 : plane 1 t119x = 0x11451114a2888a28a2229114888d22291111488a444488a4444 := by simp only [t119x,plane_cat,List.length_append,t111xl,t118xl,t111x0,t111x1,t111x2,t118x0,t118x1,t118x2] <;> decide
private theorem t119x2 : plane 2 t119x = 0x0 := by simp only [t119x,plane_cat,List.length_append,t111xl,t118xl,t111x0,t111x1,t111x2,t118x0,t118x1,t118x2] <;> decide
private def t120x : List ℕ := t104x ++ t119x
private theorem t120xl : t120x.length = 403 := by simp only [t120x,plane_cat,List.length_append,t104xl,t119xl,t104x0,t104x1,t104x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x0 : plane 0 t120x = 0x11515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11 := by simp only [t120x,plane_cat,List.length_append,t104xl,t119xl,t104x0,t104x1,t104x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x1 : plane 1 t120x = 0x451444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a4 := by simp only [t120x,plane_cat,List.length_append,t104xl,t119xl,t104x0,t104x1,t104x2,t119x0,t119x1,t119x2] <;> decide
private theorem t120x2 : plane 2 t120x = 0x0 := by simp only [t120x,plane_cat,List.length_append,t104xl,t119xl,t104x0,t104x1,t104x2,t119x0,t119x1,t119x2] <;> decide
private def t121x : List ℕ := t89x ++ t120x
private theorem t121xl : t121x.length = 806 := by simp only [t121x,plane_cat,List.length_append,t89xl,t120xl,t89x0,t89x1,t89x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x0 : plane 0 t121x = 0x8a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889 := by simp only [t121x,plane_cat,List.length_append,t89xl,t120xl,t89x0,t89x1,t89x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x1 : plane 1 t121x = 0x228a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a44522 := by simp only [t121x,plane_cat,List.length_append,t89xl,t120xl,t89x0,t89x1,t89x2,t120x0,t120x1,t120x2] <;> decide
private theorem t121x2 : plane 2 t121x = 0x0 := by simp only [t121x,plane_cat,List.length_append,t89xl,t120xl,t89x0,t89x1,t89x2,t120x0,t120x1,t120x2] <;> decide
private def t122x : List ℕ := t61x ++ t121x
private theorem t122xl : t122x.length = 1612 := by simp only [t122x,plane_cat,List.length_append,t61xl,t121xl,t61x0,t61x1,t61x2,t121x0,t121x1,t121x2] <;> decide
private theorem t122x0 : plane 0 t122x = 0x22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t122x,plane_cat,List.length_append,t61xl,t121xl,t61x0,t61x1,t61x2,t121x0,t121x1,t121x2] <;> decide
private theorem t122x1 : plane 1 t122x = 0x8a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t122x,plane_cat,List.length_append,t61xl,t121xl,t61x0,t61x1,t61x2,t121x0,t121x1,t121x2] <;> decide
private theorem t122x2 : plane 2 t122x = 0x0 := by simp only [t122x,plane_cat,List.length_append,t61xl,t121xl,t61x0,t61x1,t61x2,t121x0,t121x1,t121x2] <;> decide
private def t123x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2]
private theorem t123xl : t123x.length = 26 := by decide
private theorem t123x0 : plane 0 t123x = 0x8a8a8a := by decide
private theorem t123x1 : plane 1 t123x = 0x228a222 := by decide
private theorem t123x2 : plane 2 t123x = 0x0 := by decide
private def t124x : List ℕ := [0, 3, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private theorem t124xl : t124x.length = 25 := by decide
private theorem t124x0 : plane 0 t124x = 0x89444a := by decide
private theorem t124x1 : plane 1 t124x = 0x1222912 := by decide
private theorem t124x2 : plane 2 t124x = 0x0 := by decide
private def t125x : List ℕ := t123x ++ t124x
private theorem t125xl : t125x.length = 51 := by simp only [t125x,plane_cat,List.length_append,t123xl,t124xl,t123x0,t123x1,t123x2,t124x0,t124x1,t124x2] <;> decide
private theorem t125x0 : plane 0 t125x = 0x22511288a8a8a := by simp only [t125x,plane_cat,List.length_append,t123xl,t124xl,t123x0,t123x1,t123x2,t124x0,t124x1,t124x2] <;> decide
private theorem t125x1 : plane 1 t125x = 0x488a44a28a222 := by simp only [t125x,plane_cat,List.length_append,t123xl,t124xl,t123x0,t123x1,t123x2,t124x0,t124x1,t124x2] <;> decide
private theorem t125x2 : plane 2 t125x = 0x0 := by simp only [t125x,plane_cat,List.length_append,t123xl,t124xl,t123x0,t123x1,t123x2,t124x0,t124x1,t124x2] <;> decide
private def t126x : List ℕ := [0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]
private theorem t126xl : t126x.length = 25 := by decide
private theorem t126x0 : plane 0 t126x = 0x511514 := by decide
private theorem t126x1 : plane 1 t126x = 0x8a4446 := by decide
private theorem t126x2 : plane 2 t126x = 0x0 := by decide
private def t127x : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t127xl : t127x.length = 25 := by decide
private theorem t127x0 : plane 0 t127x = 0x2a2d11 := by decide
private theorem t127x1 : plane 1 t127x = 0x8888a4 := by decide
private theorem t127x2 : plane 2 t127x = 0x0 := by decide
private def t128x : List ℕ := t126x ++ t127x
private theorem t128xl : t128x.length = 50 := by simp only [t128x,plane_cat,List.length_append,t126xl,t127xl,t126x0,t126x1,t126x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x0 : plane 0 t128x = 0x545a22511514 := by simp only [t128x,plane_cat,List.length_append,t126xl,t127xl,t126x0,t126x1,t126x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x1 : plane 1 t128x = 0x11111488a4446 := by simp only [t128x,plane_cat,List.length_append,t126xl,t127xl,t126x0,t126x1,t126x2,t127x0,t127x1,t127x2] <;> decide
private theorem t128x2 : plane 2 t128x = 0x0 := by simp only [t128x,plane_cat,List.length_append,t126xl,t127xl,t126x0,t126x1,t126x2,t127x0,t127x1,t127x2] <;> decide
private def t129x : List ℕ := t125x ++ t128x
private theorem t129xl : t129x.length = 101 := by simp only [t129x,plane_cat,List.length_append,t125xl,t128xl,t125x0,t125x1,t125x2,t128x0,t128x1,t128x2] <;> decide
private theorem t129x0 : plane 0 t129x = 0x2a2d11288a8a22511288a8a8a := by simp only [t129x,plane_cat,List.length_append,t125xl,t128xl,t125x0,t125x1,t125x2,t128x0,t128x1,t128x2] <;> decide
private theorem t129x1 : plane 1 t129x = 0x8888a4452223488a44a28a222 := by simp only [t129x,plane_cat,List.length_append,t125xl,t128xl,t125x0,t125x1,t125x2,t128x0,t128x1,t128x2] <;> decide
private theorem t129x2 : plane 2 t129x = 0x0 := by simp only [t129x,plane_cat,List.length_append,t125xl,t128xl,t125x0,t125x1,t125x2,t128x0,t128x1,t128x2] <;> decide
private def t130x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0]
private theorem t130xl : t130x.length = 26 := by decide
private theorem t130x0 : plane 0 t130x = 0x1222251 := by decide
private theorem t130x1 : plane 1 t130x = 0x89488a := by decide
private theorem t130x2 : plane 2 t130x = 0x0 := by decide
private def t131x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0]
private theorem t131xl : t131x.length = 25 := by decide
private theorem t131x0 : plane 0 t131x = 0xb12889 := by decide
private theorem t131x1 : plane 1 t131x = 0x244522 := by decide
private theorem t131x2 : plane 2 t131x = 0x0 := by decide
private def t132x : List ℕ := t130x ++ t131x
private theorem t132xl : t132x.length = 51 := by simp only [t132x,plane_cat,List.length_append,t130xl,t131xl,t130x0,t130x1,t130x2,t131x0,t131x1,t131x2] <;> decide
private theorem t132x0 : plane 0 t132x = 0x2c4a225222251 := by simp only [t132x,plane_cat,List.length_append,t130xl,t131xl,t130x0,t130x1,t130x2,t131x0,t131x1,t131x2] <;> decide
private theorem t132x1 : plane 1 t132x = 0x91148889488a := by simp only [t132x,plane_cat,List.length_append,t130xl,t131xl,t130x0,t130x1,t130x2,t131x0,t131x1,t131x2] <;> decide
private theorem t132x2 : plane 2 t132x = 0x0 := by simp only [t132x,plane_cat,List.length_append,t130xl,t131xl,t130x0,t130x1,t130x2,t131x0,t131x1,t131x2] <;> decide
private def t133x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2]
private theorem t133xl : t133x.length = 25 := by decide
private theorem t133x0 : plane 0 t133x = 0x894454 := by decide
private theorem t133x1 : plane 1 t133x = 0x1222911 := by decide
private theorem t133x2 : plane 2 t133x = 0x0 := by decide
private def t134x : List ℕ := [0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t134xl : t134x.length = 25 := by decide
private theorem t134x0 : plane 0 t134x = 0x88a8b4 := by decide
private theorem t134x1 : plane 1 t134x = 0x522222 := by decide
private theorem t134x2 : plane 2 t134x = 0x0 := by decide
private def t135x : List ℕ := t133x ++ t134x
private theorem t135xl : t135x.length = 50 := by simp only [t135x,plane_cat,List.length_append,t133xl,t134xl,t133x0,t133x1,t133x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x0 : plane 0 t135x = 0x1115168894454 := by simp only [t135x,plane_cat,List.length_append,t133xl,t134xl,t133x0,t133x1,t133x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x1 : plane 1 t135x = 0xa44445222911 := by simp only [t135x,plane_cat,List.length_append,t133xl,t134xl,t133x0,t133x1,t133x2,t134x0,t134x1,t134x2] <;> decide
private theorem t135x2 : plane 2 t135x = 0x0 := by simp only [t135x,plane_cat,List.length_append,t133xl,t134xl,t133x0,t133x1,t133x2,t134x0,t134x1,t134x2] <;> decide
private def t136x : List ℕ := t132x ++ t135x
private theorem t136xl : t136x.length = 101 := by simp only [t136x,plane_cat,List.length_append,t132xl,t135xl,t132x0,t132x1,t132x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x0 : plane 0 t136x = 0x88a8b444a22a2c4a225222251 := by simp only [t136x,plane_cat,List.length_append,t132xl,t135xl,t132x0,t132x1,t132x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x1 : plane 1 t136x = 0x522222911488891148889488a := by simp only [t136x,plane_cat,List.length_append,t132xl,t135xl,t132x0,t132x1,t132x2,t135x0,t135x1,t135x2] <;> decide
private theorem t136x2 : plane 2 t136x = 0x0 := by simp only [t136x,plane_cat,List.length_append,t132xl,t135xl,t132x0,t132x1,t132x2,t135x0,t135x1,t135x2] <;> decide
private def t137x : List ℕ := t129x ++ t136x
private theorem t137xl : t137x.length = 202 := by simp only [t137x,plane_cat,List.length_append,t129xl,t136xl,t129x0,t129x1,t129x2,t136x0,t136x1,t136x2] <;> decide
private theorem t137x0 : plane 0 t137x = 0x1115168894454589444a4444a22a2d11288a8a22511288a8a8a := by simp only [t137x,plane_cat,List.length_append,t129xl,t136xl,t129x0,t129x1,t129x2,t136x0,t136x1,t136x2] <;> decide
private theorem t137x1 : plane 1 t137x = 0xa4444522291112229111291148888a4452223488a44a28a222 := by simp only [t137x,plane_cat,List.length_append,t129xl,t136xl,t129x0,t129x1,t129x2,t136x0,t136x1,t136x2] <;> decide
private theorem t137x2 : plane 2 t137x = 0x0 := by simp only [t137x,plane_cat,List.length_append,t129xl,t136xl,t129x0,t129x1,t129x2,t136x0,t136x1,t136x2] <;> decide
private def t138x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t138xl : t138x.length = 26 := by decide
private theorem t138x0 : plane 0 t138x = 0x22a2889 := by decide
private theorem t138x1 : plane 1 t138x = 0x888d22 := by decide
private theorem t138x2 : plane 2 t138x = 0x0 := by decide
private def t139x : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t139xl : t139x.length = 25 := by decide
private theorem t139x0 : plane 0 t139x = 0xa29128 := by decide
private theorem t139x1 : plane 1 t139x = 0x88a445 := by decide
private theorem t139x2 : plane 2 t139x = 0x0 := by decide
private def t140x : List ℕ := t138x ++ t139x
private theorem t140xl : t140x.length = 51 := by simp only [t140x,plane_cat,List.length_append,t138xl,t139xl,t138x0,t138x1,t138x2,t139x0,t139x1,t139x2] <;> decide
private theorem t140x0 : plane 0 t140x = 0x28a44a22a2889 := by simp only [t140x,plane_cat,List.length_append,t138xl,t139xl,t138x0,t138x1,t138x2,t139x0,t139x1,t139x2] <;> decide
private theorem t140x1 : plane 1 t140x = 0x2229114888d22 := by simp only [t140x,plane_cat,List.length_append,t138xl,t139xl,t138x0,t138x1,t138x2,t139x0,t139x1,t139x2] <;> decide
private theorem t140x2 : plane 2 t140x = 0x0 := by simp only [t140x,plane_cat,List.length_append,t138xl,t139xl,t138x0,t138x1,t138x2,t139x0,t139x1,t139x2] <;> decide
private def t141x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t141xl : t141x.length = 25 := by decide
private theorem t141x0 : plane 0 t141x = 0x1451151 := by decide
private theorem t141x1 : plane 1 t141x = 0x1114514 := by decide
private theorem t141x2 : plane 2 t141x = 0x0 := by decide
private def t142x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]
private theorem t142xl : t142x.length = 25 := by decide
private theorem t142x0 : plane 0 t142x = 0x4a22a2 := by decide
private theorem t142x1 : plane 1 t142x = 0x1114a28 := by decide
private theorem t142x2 : plane 2 t142x = 0x0 := by decide
private def t143x : List ℕ := t141x ++ t142x
private theorem t143xl : t143x.length = 50 := by simp only [t143x,plane_cat,List.length_append,t141xl,t142xl,t141x0,t141x1,t141x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x0 : plane 0 t143x = 0x944545451151 := by simp only [t143x,plane_cat,List.length_append,t141xl,t142xl,t141x0,t141x1,t141x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x1 : plane 1 t143x = 0x2229451114514 := by simp only [t143x,plane_cat,List.length_append,t141xl,t142xl,t141x0,t141x1,t141x2,t142x0,t142x1,t142x2] <;> decide
private theorem t143x2 : plane 2 t143x = 0x0 := by simp only [t143x,plane_cat,List.length_append,t141xl,t142xl,t141x0,t141x1,t141x2,t142x0,t142x1,t142x2] <;> decide
private def t144x : List ℕ := t140x ++ t143x
private theorem t144xl : t144x.length = 101 := by simp only [t144x,plane_cat,List.length_append,t140xl,t143xl,t140x0,t140x1,t140x2,t143x0,t143x1,t143x2] <;> decide
private theorem t144x0 : plane 0 t144x = 0x4a22a2a288a8a8a44a22a2889 := by simp only [t144x,plane_cat,List.length_append,t140xl,t143xl,t140x0,t140x1,t140x2,t143x0,t143x1,t143x2] <;> decide
private theorem t144x1 : plane 1 t144x = 0x1114a2888a28a2229114888d22 := by simp only [t144x,plane_cat,List.length_append,t140xl,t143xl,t140x0,t140x1,t140x2,t143x0,t143x1,t143x2] <;> decide
private theorem t144x2 : plane 2 t144x = 0x0 := by simp only [t144x,plane_cat,List.length_append,t140xl,t143xl,t140x0,t140x1,t140x2,t143x0,t143x1,t143x2] <;> decide
private def t145x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t145xl : t145x.length = 25 := by decide
private theorem t145x0 : plane 0 t145x = 0x2a28a2 := by decide
private theorem t145x1 : plane 1 t145x = 0x888d14 := by decide
private theorem t145x2 : plane 2 t145x = 0x0 := by decide
private def t146x : List ℕ := t145x ++ t48x
private theorem t146xl : t146x.length = 50 := by simp only [t146x,plane_cat,List.length_append,t145xl,t48xl,t145x0,t145x1,t145x2,t48x0,t48x1,t48x2] <;> decide
private theorem t146x0 : plane 0 t146x = 0xb444a22a28a2 := by simp only [t146x,plane_cat,List.length_append,t145xl,t48xl,t145x0,t145x1,t145x2,t48x0,t48x1,t48x2] <;> decide
private theorem t146x1 : plane 1 t146x = 0x2229114888d14 := by simp only [t146x,plane_cat,List.length_append,t145xl,t48xl,t145x0,t145x1,t145x2,t48x0,t48x1,t48x2] <;> decide
private theorem t146x2 : plane 2 t146x = 0x0 := by simp only [t146x,plane_cat,List.length_append,t145xl,t48xl,t145x0,t145x1,t145x2,t48x0,t48x1,t48x2] <;> decide
private def t147x : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t147xl : t147x.length = 25 := by decide
private theorem t147x0 : plane 0 t147x = 0xa22522 := by decide
private theorem t147x1 : plane 1 t147x = 0x1148889 := by decide
private theorem t147x2 : plane 2 t147x = 0x0 := by decide
private def t148x : List ℕ := t49x ++ t147x
private theorem t148xl : t148x.length = 50 := by simp only [t148x,plane_cat,List.length_append,t49xl,t147xl,t49x0,t49x1,t49x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x0 : plane 0 t148x = 0x1444a4444a22a := by simp only [t148x,plane_cat,List.length_append,t49xl,t147xl,t49x0,t49x1,t49x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x1 : plane 1 t148x = 0x2291112911488 := by simp only [t148x,plane_cat,List.length_append,t49xl,t147xl,t49x0,t49x1,t49x2,t147x0,t147x1,t147x2] <;> decide
private theorem t148x2 : plane 2 t148x = 0x0 := by simp only [t148x,plane_cat,List.length_append,t49xl,t147xl,t49x0,t49x1,t49x2,t147x0,t147x1,t147x2] <;> decide
private def t149x : List ℕ := t146x ++ t148x
private theorem t149xl : t149x.length = 100 := by simp only [t149x,plane_cat,List.length_append,t146xl,t148xl,t146x0,t146x1,t146x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x0 : plane 0 t149x = 0x51129111288a8b444a22a28a2 := by simp only [t149x,plane_cat,List.length_append,t146xl,t148xl,t146x0,t146x1,t146x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x1 : plane 1 t149x = 0x8a4444a445222229114888d14 := by simp only [t149x,plane_cat,List.length_append,t146xl,t148xl,t146x0,t146x1,t146x2,t148x0,t148x1,t148x2] <;> decide
private theorem t149x2 : plane 2 t149x = 0x0 := by simp only [t149x,plane_cat,List.length_append,t146xl,t148xl,t146x0,t146x1,t146x2,t148x0,t148x1,t148x2] <;> decide
private def t150x : List ℕ := t144x ++ t149x
private theorem t150xl : t150x.length = 201 := by simp only [t150x,plane_cat,List.length_append,t144xl,t149xl,t144x0,t144x1,t144x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x0 : plane 0 t150x = 0xa2252222511516889445451444a22a2a288a8a8a44a22a2889 := by simp only [t150x,plane_cat,List.length_append,t144xl,t149xl,t144x0,t144x1,t144x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x1 : plane 1 t150x = 0x1148889488a444452229111a29114a2888a28a2229114888d22 := by simp only [t150x,plane_cat,List.length_append,t144xl,t149xl,t144x0,t144x1,t144x2,t149x0,t149x1,t149x2] <;> decide
private theorem t150x2 : plane 2 t150x = 0x0 := by simp only [t150x,plane_cat,List.length_append,t144xl,t149xl,t144x0,t144x1,t144x2,t149x0,t149x1,t149x2] <;> decide
private def t151x : List ℕ := t137x ++ t150x
private theorem t151xl : t151x.length = 403 := by simp only [t151x,plane_cat,List.length_append,t137xl,t150xl,t137x0,t137x1,t137x2,t150x0,t150x1,t150x2] <;> decide
private theorem t151x0 : plane 0 t151x = 0x28894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a := by simp only [t151x,plane_cat,List.length_append,t137xl,t150xl,t137x0,t137x1,t137x2,t150x0,t150x1,t150x2] <;> decide
private theorem t151x1 : plane 1 t151x = 0x452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a222 := by simp only [t151x,plane_cat,List.length_append,t137xl,t150xl,t137x0,t137x1,t137x2,t150x0,t150x1,t150x2] <;> decide
private theorem t151x2 : plane 2 t151x = 0x0 := by simp only [t151x,plane_cat,List.length_append,t137xl,t150xl,t137x0,t137x1,t137x2,t150x0,t150x1,t150x2] <;> decide
private def t152x : List ℕ := [0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t152xl : t152x.length = 26 := by decide
private theorem t152x0 : plane 0 t152x = 0x1115162 := by decide
private theorem t152x1 : plane 1 t152x = 0xa44448 := by decide
private theorem t152x2 : plane 2 t152x = 0x0 := by decide
private def t153x : List ℕ := t152x ++ t3x
private theorem t153xl : t153x.length = 51 := by simp only [t153x,plane_cat,List.length_append,t152xl,t3xl,t152x0,t152x1,t152x2,t3x0,t3x1,t3x2] <;> decide
private theorem t153x0 : plane 0 t153x = 0x545a225115162 := by simp only [t153x,plane_cat,List.length_append,t152xl,t3xl,t152x0,t152x1,t152x2,t3x0,t3x1,t3x2] <;> decide
private theorem t153x1 : plane 1 t153x = 0x1111488a44448 := by simp only [t153x,plane_cat,List.length_append,t152xl,t3xl,t152x0,t152x1,t152x2,t3x0,t3x1,t3x2] <;> decide
private theorem t153x2 : plane 2 t153x = 0x0 := by simp only [t153x,plane_cat,List.length_append,t152xl,t3xl,t152x0,t152x1,t152x2,t3x0,t3x1,t3x2] <;> decide
private def t154x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2]
private theorem t154xl : t154x.length = 25 := by decide
private theorem t154x0 : plane 0 t154x = 0x511288 := by decide
private theorem t154x1 : plane 1 t154x = 0x11a4452 := by decide
private theorem t154x2 : plane 2 t154x = 0x0 := by decide
private def t155x : List ℕ := t154x ++ t49x
private theorem t155xl : t155x.length = 50 := by simp only [t155x,plane_cat,List.length_append,t154xl,t49xl,t154x0,t154x1,t154x2,t49x0,t49x1,t49x2] <;> decide
private theorem t155x0 : plane 0 t155x = 0x894454511288 := by simp only [t155x,plane_cat,List.length_append,t154xl,t49xl,t154x0,t154x1,t154x2,t49x0,t49x1,t49x2] <;> decide
private theorem t155x1 : plane 1 t155x = 0x12229111a4452 := by simp only [t155x,plane_cat,List.length_append,t154xl,t49xl,t154x0,t154x1,t154x2,t49x0,t49x1,t49x2] <;> decide
private theorem t155x2 : plane 2 t155x = 0x0 := by simp only [t155x,plane_cat,List.length_append,t154xl,t49xl,t154x0,t154x1,t154x2,t49x0,t49x1,t49x2] <;> decide
private def t156x : List ℕ := t153x ++ t155x
private theorem t156xl : t156x.length = 101 := by simp only [t156x,plane_cat,List.length_append,t153xl,t155xl,t153x0,t153x1,t153x2,t155x0,t155x1,t155x2] <;> decide
private theorem t156x0 : plane 0 t156x = 0x44a22a288944545a225115162 := by simp only [t156x,plane_cat,List.length_append,t153xl,t155xl,t153x0,t153x1,t153x2,t155x0,t155x1,t155x2] <;> decide
private theorem t156x1 : plane 1 t156x = 0x9114888d22291111488a44448 := by simp only [t156x,plane_cat,List.length_append,t153xl,t155xl,t153x0,t153x1,t153x2,t155x0,t155x1,t155x2] <;> decide
private theorem t156x2 : plane 2 t156x = 0x0 := by simp only [t156x,plane_cat,List.length_append,t153xl,t155xl,t153x0,t153x1,t153x2,t155x0,t155x1,t155x2] <;> decide
private def t157x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t157xl : t157x.length = 26 := by decide
private theorem t157x0 : plane 0 t157x = 0x454545 := by decide
private theorem t157x1 : plane 1 t157x = 0x1145111 := by decide
private theorem t157x2 : plane 2 t157x = 0x0 := by decide
private def t158x : List ℕ := t157x ++ t115x
private theorem t158xl : t158x.length = 51 := by simp only [t158x,plane_cat,List.length_append,t157xl,t115xl,t157x0,t157x1,t157x2,t115x0,t115x1,t115x2] <;> decide
private theorem t158x0 : plane 0 t158x = 0x1151514454545 := by simp only [t158x,plane_cat,List.length_append,t157xl,t115xl,t157x0,t157x1,t157x2,t115x0,t115x1,t115x2] <;> decide
private theorem t158x1 : plane 1 t158x = 0x2514445145111 := by simp only [t158x,plane_cat,List.length_append,t157xl,t115xl,t157x0,t157x1,t157x2,t115x0,t115x1,t115x2] <;> decide
private theorem t158x2 : plane 2 t158x = 0x0 := by simp only [t158x,plane_cat,List.length_append,t157xl,t115xl,t157x0,t157x1,t157x2,t115x0,t115x1,t115x2] <;> decide
private def t159x : List ℕ := t11x ++ t22x
private theorem t159xl : t159x.length = 50 := by simp only [t159x,plane_cat,List.length_append,t11xl,t22xl,t11x0,t11x1,t11x2,t22x0,t22x1,t22x2] <;> decide
private theorem t159x0 : plane 0 t159x = 0x1a2251151444a := by simp only [t159x,plane_cat,List.length_append,t11xl,t22xl,t11x0,t11x1,t11x2,t22x0,t22x1,t22x2] <;> decide
private theorem t159x1 : plane 1 t159x = 0x11488a4446911 := by simp only [t159x,plane_cat,List.length_append,t11xl,t22xl,t11x0,t11x1,t11x2,t22x0,t22x1,t22x2] <;> decide
private theorem t159x2 : plane 2 t159x = 0x0 := by simp only [t159x,plane_cat,List.length_append,t11xl,t22xl,t11x0,t11x1,t11x2,t22x0,t22x1,t22x2] <;> decide
private def t160x : List ℕ := t158x ++ t159x
private theorem t160xl : t160x.length = 101 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x0 : plane 0 t160x = 0xd11288a8a2251151514454545 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x1 : plane 1 t160x = 0x8a4452223488a514445145111 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private theorem t160x2 : plane 2 t160x = 0x0 := by simp only [t160x,plane_cat,List.length_append,t158xl,t159xl,t158x0,t158x1,t158x2,t159x0,t159x1,t159x2] <;> decide
private def t161x : List ℕ := t156x ++ t160x
private theorem t161xl : t161x.length = 202 := by simp only [t161x,plane_cat,List.length_append,t156xl,t160xl,t156x0,t156x1,t156x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x0 : plane 0 t161x = 0x1a2251151444a22a2a288a8a8a44a22a288944545a225115162 := by simp only [t161x,plane_cat,List.length_append,t156xl,t160xl,t156x0,t156x1,t156x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x1 : plane 1 t161x = 0x11488a44469114a2888a28a2229114888d22291111488a44448 := by simp only [t161x,plane_cat,List.length_append,t156xl,t160xl,t156x0,t156x1,t156x2,t160x0,t160x1,t160x2] <;> decide
private theorem t161x2 : plane 2 t161x = 0x0 := by simp only [t161x,plane_cat,List.length_append,t156xl,t160xl,t156x0,t156x1,t156x2,t160x0,t160x1,t160x2] <;> decide
private def t162x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1]
private theorem t162xl : t162x.length = 26 := by decide
private theorem t162x0 : plane 0 t162x = 0x2251151 := by decide
private theorem t162x1 : plane 1 t162x = 0x88a444 := by decide
private theorem t162x2 : plane 2 t162x = 0x0 := by decide
private def t163x : List ℕ := [2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t163xl : t163x.length = 25 := by decide
private theorem t163x0 : plane 0 t163x = 0x889488 := by decide
private theorem t163x1 : plane 1 t163x = 0x522225 := by decide
private theorem t163x2 : plane 2 t163x = 0x0 := by decide
private def t164x : List ℕ := t162x ++ t163x
private theorem t164xl : t164x.length = 51 := by simp only [t164x,plane_cat,List.length_append,t162xl,t163xl,t162x0,t162x1,t162x2,t163x0,t163x1,t163x2] <;> decide
private theorem t164x0 : plane 0 t164x = 0x2225222251151 := by simp only [t164x,plane_cat,List.length_append,t162xl,t163xl,t162x0,t162x1,t162x2,t163x0,t163x1,t163x2] <;> decide
private theorem t164x1 : plane 1 t164x = 0x148889488a444 := by simp only [t164x,plane_cat,List.length_append,t162xl,t163xl,t162x0,t162x1,t162x2,t163x0,t163x1,t163x2] <;> decide
private theorem t164x2 : plane 2 t164x = 0x0 := by simp only [t164x,plane_cat,List.length_append,t162xl,t163xl,t162x0,t162x1,t162x2,t163x0,t163x1,t163x2] <;> decide
private def t165x : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0]
private theorem t165xl : t165x.length = 25 := by decide
private theorem t165x0 : plane 0 t165x = 0x454589 := by decide
private theorem t165x1 : plane 1 t165x = 0x911122 := by decide
private theorem t165x2 : plane 2 t165x = 0x0 := by decide
private def t166x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t166xl : t166x.length = 25 := by decide
private theorem t166x0 : plane 0 t166x = 0x8b444a := by decide
private theorem t166x1 : plane 1 t166x = 0x222911 := by decide
private theorem t166x2 : plane 2 t166x = 0x0 := by decide
private def t167x : List ℕ := t165x ++ t166x
private theorem t167xl : t167x.length = 50 := by simp only [t167x,plane_cat,List.length_append,t165xl,t166xl,t165x0,t165x1,t165x2,t166x0,t166x1,t166x2] <;> decide
private theorem t167x0 : plane 0 t167x = 0x1168894454589 := by simp only [t167x,plane_cat,List.length_append,t165xl,t166xl,t165x0,t165x1,t165x2,t166x0,t166x1,t166x2] <;> decide
private theorem t167x1 : plane 1 t167x = 0x445222911122 := by simp only [t167x,plane_cat,List.length_append,t165xl,t166xl,t165x0,t165x1,t165x2,t166x0,t166x1,t166x2] <;> decide
private theorem t167x2 : plane 2 t167x = 0x0 := by simp only [t167x,plane_cat,List.length_append,t165xl,t166xl,t165x0,t165x1,t165x2,t166x0,t166x1,t166x2] <;> decide
private def t168x : List ℕ := t164x ++ t167x
private theorem t168xl : t168x.length = 101 := by simp only [t168x,plane_cat,List.length_append,t164xl,t167xl,t164x0,t164x1,t164x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x0 : plane 0 t168x = 0x8b444a22a2c4a225222251151 := by simp only [t168x,plane_cat,List.length_append,t164xl,t167xl,t164x0,t164x1,t164x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x1 : plane 1 t168x = 0x222911488891148889488a444 := by simp only [t168x,plane_cat,List.length_append,t164xl,t167xl,t164x0,t164x1,t164x2,t167x0,t167x1,t167x2] <;> decide
private theorem t168x2 : plane 2 t168x = 0x0 := by simp only [t168x,plane_cat,List.length_append,t164xl,t167xl,t164x0,t164x1,t164x2,t167x0,t167x1,t167x2] <;> decide
private def t169x : List ℕ := t32x ++ t23x
private theorem t169xl : t169x.length = 50 := by simp only [t169x,plane_cat,List.length_append,t32xl,t23xl,t32x0,t32x1,t32x2,t23x0,t23x1,t23x2] <;> decide
private theorem t169x0 : plane 0 t169x = 0x4a22a2889445 := by simp only [t169x,plane_cat,List.length_append,t32xl,t23xl,t32x0,t32x1,t32x2,t23x0,t23x1,t23x2] <;> decide
private theorem t169x1 : plane 1 t169x = 0x1114888d22291 := by simp only [t169x,plane_cat,List.length_append,t32xl,t23xl,t32x0,t32x1,t32x2,t23x0,t23x1,t23x2] <;> decide
private theorem t169x2 : plane 2 t169x = 0x0 := by simp only [t169x,plane_cat,List.length_append,t32xl,t23xl,t32x0,t32x1,t32x2,t23x0,t23x1,t23x2] <;> decide
private def t170x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2]
private theorem t170xl : t170x.length = 25 := by decide
private theorem t170x0 : plane 0 t170x = 0x545451 := by decide
private theorem t170x1 : plane 1 t170x = 0x1451114 := by decide
private theorem t170x2 : plane 2 t170x = 0x0 := by decide
private def t171x : List ℕ := t34x ++ t170x
private theorem t171xl : t171x.length = 50 := by simp only [t171x,plane_cat,List.length_append,t34xl,t170xl,t34x0,t34x1,t34x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x0 : plane 0 t171x = 0xa8a8a22a2a29 := by simp only [t171x,plane_cat,List.length_append,t34xl,t170xl,t34x0,t34x1,t34x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x1 : plane 1 t171x = 0x28a2228a2888a := by simp only [t171x,plane_cat,List.length_append,t34xl,t170xl,t34x0,t34x1,t34x2,t170x0,t170x1,t170x2] <;> decide
private theorem t171x2 : plane 2 t171x = 0x0 := by simp only [t171x,plane_cat,List.length_append,t34xl,t170xl,t34x0,t34x1,t34x2,t170x0,t170x1,t170x2] <;> decide
private def t172x : List ℕ := t169x ++ t171x
private theorem t172xl : t172x.length = 100 := by simp only [t172x,plane_cat,List.length_append,t169xl,t171xl,t169x0,t169x1,t169x2,t171x0,t171x1,t171x2] <;> decide
private theorem t172x0 : plane 0 t172x = 0x2a2a288a8a8a44a22a2889445 := by simp only [t172x,plane_cat,List.length_append,t169xl,t171xl,t169x0,t169x1,t169x2,t171x0,t171x1,t171x2] <;> decide
private theorem t172x1 : plane 1 t172x = 0xa2888a28a2229114888d22291 := by simp only [t172x,plane_cat,List.length_append,t169xl,t171xl,t169x0,t169x1,t169x2,t171x0,t171x1,t171x2] <;> decide
private theorem t172x2 : plane 2 t172x = 0x0 := by simp only [t172x,plane_cat,List.length_append,t169xl,t171xl,t169x0,t169x1,t169x2,t171x0,t171x1,t171x2] <;> decide
private def t173x : List ℕ := t168x ++ t172x
private theorem t173xl : t173x.length = 201 := by simp only [t173x,plane_cat,List.length_append,t168xl,t172xl,t168x0,t168x1,t168x2,t172x0,t172x1,t172x2] <;> decide
private theorem t173x0 : plane 0 t173x = 0x545451151514894454511288a8b444a22a2c4a225222251151 := by simp only [t173x,plane_cat,List.length_append,t168xl,t172xl,t168x0,t168x1,t168x2,t172x0,t172x1,t172x2] <;> decide
private theorem t173x1 : plane 1 t173x = 0x14511145144452229111a44522222911488891148889488a444 := by simp only [t173x,plane_cat,List.length_append,t168xl,t172xl,t168x0,t168x1,t168x2,t172x0,t172x1,t172x2] <;> decide
private theorem t173x2 : plane 2 t173x = 0x0 := by simp only [t173x,plane_cat,List.length_append,t168xl,t172xl,t168x0,t168x1,t168x2,t172x0,t172x1,t172x2] <;> decide
private def t174x : List ℕ := t161x ++ t173x
private theorem t174xl : t174x.length = 403 := by simp only [t174x,plane_cat,List.length_append,t161xl,t173xl,t161x0,t161x1,t161x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x0 : plane 0 t174x = 0x1515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a225115162 := by simp only [t174x,plane_cat,List.length_append,t161xl,t173xl,t161x0,t161x1,t161x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x1 : plane 1 t174x = 0x514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a44448 := by simp only [t174x,plane_cat,List.length_append,t161xl,t173xl,t161x0,t161x1,t161x2,t173x0,t173x1,t173x2] <;> decide
private theorem t174x2 : plane 2 t174x = 0x0 := by simp only [t174x,plane_cat,List.length_append,t161xl,t173xl,t161x0,t161x1,t161x2,t173x0,t173x1,t173x2] <;> decide
private def t175x : List ℕ := t151x ++ t174x
private theorem t175xl : t175x.length = 806 := by simp only [t175x,plane_cat,List.length_append,t151xl,t174xl,t151x0,t151x1,t151x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x0 : plane 0 t175x = 0xa8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a := by simp only [t175x,plane_cat,List.length_append,t151xl,t174xl,t151x0,t151x1,t151x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x1 : plane 1 t175x = 0x28a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a222 := by simp only [t175x,plane_cat,List.length_append,t151xl,t174xl,t151x0,t151x1,t151x2,t174x0,t174x1,t174x2] <;> decide
private theorem t175x2 : plane 2 t175x = 0x0 := by simp only [t175x,plane_cat,List.length_append,t151xl,t174xl,t151x0,t151x1,t151x2,t174x0,t174x1,t174x2] <;> decide
private def t176x : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 2, 0, 1]
private theorem t176xl : t176x.length = 26 := by decide
private theorem t176x0 : plane 0 t176x = 0x25454a2 := by decide
private theorem t176x1 : plane 1 t176x = 0x911114 := by decide
private theorem t176x2 : plane 2 t176x = 0x0 := by decide
private def t177x : List ℕ := t176x ++ t154x
private theorem t177xl : t177x.length = 51 := by simp only [t177x,plane_cat,List.length_append,t176xl,t154xl,t176x0,t176x1,t176x2,t154x0,t154x1,t154x2] <;> decide
private theorem t177x0 : plane 0 t177x = 0x1444a225454a2 := by simp only [t177x,plane_cat,List.length_append,t176xl,t154xl,t176x0,t176x1,t176x2,t154x0,t154x1,t154x2] <;> decide
private theorem t177x1 : plane 1 t177x = 0x4691148911114 := by simp only [t177x,plane_cat,List.length_append,t176xl,t154xl,t176x0,t176x1,t176x2,t154x0,t154x1,t154x2] <;> decide
private theorem t177x2 : plane 2 t177x = 0x0 := by simp only [t177x,plane_cat,List.length_append,t176xl,t154xl,t176x0,t176x1,t176x2,t154x0,t154x1,t154x2] <;> decide
private def t178x : List ℕ := [2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t178xl : t178x.length = 25 := by decide
private theorem t178x0 : plane 0 t178x = 0x144545a := by decide
private theorem t178x1 : plane 1 t178x = 0x291111 := by decide
private theorem t178x2 : plane 2 t178x = 0x0 := by decide
private def t179x : List ℕ := t49x ++ t178x
private theorem t179xl : t179x.length = 50 := by simp only [t179x,plane_cat,List.length_append,t49xl,t178xl,t49x0,t49x1,t49x2,t178x0,t178x1,t178x2] <;> decide
private theorem t179x0 : plane 0 t179x = 0x288a8b444a22a := by simp only [t179x,plane_cat,List.length_append,t49xl,t178xl,t49x0,t49x1,t49x2,t178x0,t178x1,t178x2] <;> decide
private theorem t179x1 : plane 1 t179x = 0x522222911488 := by simp only [t179x,plane_cat,List.length_append,t49xl,t178xl,t49x0,t49x1,t49x2,t178x0,t178x1,t178x2] <;> decide
private theorem t179x2 : plane 2 t179x = 0x0 := by simp only [t179x,plane_cat,List.length_append,t49xl,t178xl,t49x0,t49x1,t49x2,t178x0,t178x1,t178x2] <;> decide
private def t180x : List ℕ := t177x ++ t179x
private theorem t180xl : t180x.length = 101 := by simp only [t180x,plane_cat,List.length_append,t177xl,t179xl,t177x0,t177x1,t177x2,t179x0,t179x1,t179x2] <;> decide
private theorem t180x0 : plane 0 t180x = 0x144545a2251151444a225454a2 := by simp only [t180x,plane_cat,List.length_append,t177xl,t179xl,t177x0,t177x1,t177x2,t179x0,t179x1,t179x2] <;> decide
private theorem t180x1 : plane 1 t180x = 0x291111488a444691148911114 := by simp only [t180x,plane_cat,List.length_append,t177xl,t179xl,t177x0,t177x1,t177x2,t179x0,t179x1,t179x2] <;> decide
private theorem t180x2 : plane 2 t180x = 0x0 := by simp only [t180x,plane_cat,List.length_append,t177xl,t179xl,t177x0,t177x1,t177x2,t179x0,t179x1,t179x2] <;> decide
private def t181x : List ℕ := [2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t181xl : t181x.length = 26 := by decide
private theorem t181x0 : plane 0 t181x = 0x4a4444 := by decide
private theorem t181x1 : plane 1 t181x = 0x1111291 := by decide
private theorem t181x2 : plane 2 t181x = 0x0 := by decide
private def t182x : List ℕ := [1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t182xl : t182x.length = 25 := by decide
private theorem t182x0 : plane 0 t182x = 0x1516251 := by decide
private theorem t182x1 : plane 1 t182x = 0x44488a := by decide
private theorem t182x2 : plane 2 t182x = 0x0 := by decide
private def t183x : List ℕ := t181x ++ t182x
private theorem t183xl : t183x.length = 51 := by simp only [t183x,plane_cat,List.length_append,t181xl,t182xl,t181x0,t181x1,t181x2,t182x0,t182x1,t182x2] <;> decide
private theorem t183x0 : plane 0 t183x = 0x54589444a4444 := by simp only [t183x,plane_cat,List.length_append,t181xl,t182xl,t181x0,t181x1,t181x2,t182x0,t182x1,t182x2] <;> decide
private theorem t183x1 : plane 1 t183x = 0x1112229111291 := by simp only [t183x,plane_cat,List.length_append,t181xl,t182xl,t181x0,t181x1,t181x2,t182x0,t182x1,t182x2] <;> decide
private theorem t183x2 : plane 2 t183x = 0x0 := by simp only [t183x,plane_cat,List.length_append,t181xl,t182xl,t181x0,t181x1,t181x2,t182x0,t182x1,t182x2] <;> decide
private def t184x : List ℕ := t183x ++ t24x
private theorem t184xl : t184x.length = 101 := by simp only [t184x,plane_cat,List.length_append,t183xl,t24xl,t183x0,t183x1,t183x2,t24x0,t24x1,t24x2] <;> decide
private theorem t184x0 : plane 0 t184x = 0x25115168894454589444a4444 := by simp only [t184x,plane_cat,List.length_append,t183xl,t24xl,t183x0,t183x1,t183x2,t24x0,t24x1,t24x2] <;> decide
private theorem t184x1 : plane 1 t184x = 0x88a4444522291112229111291 := by simp only [t184x,plane_cat,List.length_append,t183xl,t24xl,t183x0,t183x1,t183x2,t24x0,t24x1,t24x2] <;> decide
private theorem t184x2 : plane 2 t184x = 0x0 := by simp only [t184x,plane_cat,List.length_append,t183xl,t24xl,t183x0,t183x1,t183x2,t24x0,t24x1,t24x2] <;> decide
private def t185x : List ℕ := t180x ++ t184x
private theorem t185xl : t185x.length = 202 := by simp only [t185x,plane_cat,List.length_append,t180xl,t184xl,t180x0,t180x1,t180x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x0 : plane 0 t185x = 0x4a22a2d11288a8b128894888944545a2251151444a225454a2 := by simp only [t185x,plane_cat,List.length_append,t180xl,t184xl,t180x0,t180x1,t180x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x1 : plane 1 t185x = 0x11148888a44522224452222522291111488a444691148911114 := by simp only [t185x,plane_cat,List.length_append,t180xl,t184xl,t180x0,t180x1,t180x2,t184x0,t184x1,t184x2] <;> decide
private theorem t185x2 : plane 2 t185x = 0x0 := by simp only [t185x,plane_cat,List.length_append,t180xl,t184xl,t180x0,t180x1,t180x2,t184x0,t184x1,t184x2] <;> decide
private def t186x : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2]
private theorem t186xl : t186x.length = 26 := by decide
private theorem t186x0 : plane 0 t186x = 0x1445451 := by decide
private theorem t186x1 : plane 1 t186x = 0x229111a := by decide
private theorem t186x2 : plane 2 t186x = 0x0 := by decide
private def t187x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t187xl : t187x.length = 25 := by decide
private theorem t187x0 : plane 0 t187x = 0x1454522 := by decide
private theorem t187x1 : plane 1 t187x = 0x511148 := by decide
private theorem t187x2 : plane 2 t187x = 0x0 := by decide
private def t188x : List ℕ := t186x ++ t187x
private theorem t188xl : t188x.length = 51 := by simp only [t188x,plane_cat,List.length_append,t186xl,t187xl,t186x0,t186x1,t186x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x0 : plane 0 t188x = 0x5151489445451 := by simp only [t188x,plane_cat,List.length_append,t186xl,t187xl,t186x0,t186x1,t186x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x1 : plane 1 t188x = 0x144452229111a := by simp only [t188x,plane_cat,List.length_append,t186xl,t187xl,t186x0,t186x1,t186x2,t187x0,t187x1,t187x2] <;> decide
private theorem t188x2 : plane 2 t188x = 0x0 := by simp only [t188x,plane_cat,List.length_append,t186xl,t187xl,t186x0,t186x1,t186x2,t187x0,t187x1,t187x2] <;> decide
private def t189x : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t189xl : t189x.length = 25 := by decide
private theorem t189x0 : plane 0 t189x = 0x8a8a22 := by decide
private theorem t189x1 : plane 1 t189x = 0xa2228a := by decide
private theorem t189x2 : plane 2 t189x = 0x0 := by decide
private def t190x : List ℕ := [1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t190xl : t190x.length = 25 := by decide
private theorem t190x0 : plane 0 t190x = 0x889445 := by decide
private theorem t190x1 : plane 1 t190x = 0x522294 := by decide
private theorem t190x2 : plane 2 t190x = 0x0 := by decide
private def t191x : List ℕ := t189x ++ t190x
private theorem t191xl : t191x.length = 50 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x0 : plane 0 t191x = 0x111288a8a8a22 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x1 : plane 1 t191x = 0xa44528a2228a := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private theorem t191x2 : plane 2 t191x = 0x0 := by simp only [t191x,plane_cat,List.length_append,t189xl,t190xl,t189x0,t189x1,t189x2,t190x0,t190x1,t190x2] <;> decide
private def t192x : List ℕ := t188x ++ t191x
private theorem t192xl : t192x.length = 101 := by simp only [t192x,plane_cat,List.length_append,t188xl,t191xl,t188x0,t188x1,t188x2,t191x0,t191x1,t191x2] <;> decide
private theorem t192x0 : plane 0 t192x = 0x8894454545115151489445451 := by simp only [t192x,plane_cat,List.length_append,t188xl,t191xl,t188x0,t188x1,t188x2,t191x0,t191x1,t191x2] <;> decide
private theorem t192x1 : plane 1 t192x = 0x522294511145144452229111a := by simp only [t192x,plane_cat,List.length_append,t188xl,t191xl,t188x0,t188x1,t188x2,t191x0,t191x1,t191x2] <;> decide
private theorem t192x2 : plane 2 t192x = 0x0 := by simp only [t192x,plane_cat,List.length_append,t188xl,t191xl,t188x0,t188x1,t188x2,t191x0,t191x1,t191x2] <;> decide
private def t193x : List ℕ := [1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]
private theorem t193xl : t193x.length = 25 := by decide
private theorem t193x0 : plane 0 t193x = 0x1445451 := by decide
private theorem t193x1 : plane 1 t193x = 0x29111a := by decide
private theorem t193x2 : plane 2 t193x = 0x0 := by decide
private def t194x : List ℕ := t193x ++ t108x
private theorem t194xl : t194x.length = 50 := by simp only [t194x,plane_cat,List.length_append,t193xl,t108xl,t193x0,t193x1,t193x2,t108x0,t108x1,t108x2] <;> decide
private theorem t194x0 : plane 0 t194x = 0x1516889445451 := by simp only [t194x,plane_cat,List.length_append,t193xl,t108xl,t193x0,t193x1,t193x2,t108x0,t108x1,t108x2] <;> decide
private theorem t194x1 : plane 1 t194x = 0x44452229111a := by simp only [t194x,plane_cat,List.length_append,t193xl,t108xl,t193x0,t193x1,t193x2,t108x0,t108x1,t108x2] <;> decide
private theorem t194x2 : plane 2 t194x = 0x0 := by simp only [t194x,plane_cat,List.length_append,t193xl,t108xl,t193x0,t193x1,t193x2,t108x0,t108x1,t108x2] <;> decide
private def t195x : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]
private theorem t195xl : t195x.length = 25 := by decide
private theorem t195x0 : plane 0 t195x = 0x888944 := by decide
private theorem t195x1 : plane 1 t195x = 0x252229 := by decide
private theorem t195x2 : plane 2 t195x = 0x0 := by decide
private def t196x : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3]
private theorem t196xl : t196x.length = 25 := by decide
private theorem t196x0 : plane 0 t196x = 0x189444a := by decide
private theorem t196x1 : plane 1 t196x = 0x1222911 := by decide
private theorem t196x2 : plane 2 t196x = 0x0 := by decide
private def t197x : List ℕ := t195x ++ t196x
private theorem t197xl : t197x.length = 50 := by simp only [t197x,plane_cat,List.length_append,t195xl,t196xl,t195x0,t195x1,t195x2,t196x0,t196x1,t196x2] <;> decide
private theorem t197x0 : plane 0 t197x = 0x3128894888944 := by simp only [t197x,plane_cat,List.length_append,t195xl,t196xl,t195x0,t195x1,t195x2,t196x0,t196x1,t196x2] <;> decide
private theorem t197x1 : plane 1 t197x = 0x2445222252229 := by simp only [t197x,plane_cat,List.length_append,t195xl,t196xl,t195x0,t195x1,t195x2,t196x0,t196x1,t196x2] <;> decide
private theorem t197x2 : plane 2 t197x = 0x0 := by simp only [t197x,plane_cat,List.length_append,t195xl,t196xl,t195x0,t195x1,t195x2,t196x0,t196x1,t196x2] <;> decide
private def t198x : List ℕ := t194x ++ t197x
private theorem t198xl : t198x.length = 100 := by simp only [t198x,plane_cat,List.length_append,t194xl,t197xl,t194x0,t194x1,t194x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x0 : plane 0 t198x = 0xc4a2252222511516889445451 := by simp only [t198x,plane_cat,List.length_append,t194xl,t197xl,t194x0,t194x1,t194x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x1 : plane 1 t198x = 0x91148889488a444452229111a := by simp only [t198x,plane_cat,List.length_append,t194xl,t197xl,t194x0,t194x1,t194x2,t197x0,t197x1,t197x2] <;> decide
private theorem t198x2 : plane 2 t198x = 0x0 := by simp only [t198x,plane_cat,List.length_append,t194xl,t197xl,t194x0,t194x1,t194x2,t197x0,t197x1,t197x2] <;> decide
private def t199x : List ℕ := t192x ++ t198x
private theorem t199xl : t199x.length = 201 := by simp only [t199x,plane_cat,List.length_append,t192xl,t198xl,t192x0,t192x1,t192x2,t198x0,t198x1,t198x2] <;> decide
private theorem t199x0 : plane 0 t199x = 0x189444a4444a22a2d11288a8a28894454545115151489445451 := by simp only [t199x,plane_cat,List.length_append,t192xl,t198xl,t192x0,t192x1,t192x2,t198x0,t198x1,t198x2] <;> decide
private theorem t199x1 : plane 1 t199x = 0x12229111291148888a44522234522294511145144452229111a := by simp only [t199x,plane_cat,List.length_append,t192xl,t198xl,t192x0,t192x1,t192x2,t198x0,t198x1,t198x2] <;> decide
private theorem t199x2 : plane 2 t199x = 0x0 := by simp only [t199x,plane_cat,List.length_append,t192xl,t198xl,t192x0,t192x1,t192x2,t198x0,t198x1,t198x2] <;> decide
private def t200x : List ℕ := t185x ++ t199x
private theorem t200xl : t200x.length = 403 := by simp only [t200x,plane_cat,List.length_append,t185xl,t199xl,t185x0,t185x1,t185x2,t199x0,t199x1,t199x2] <;> decide
private theorem t200x0 : plane 0 t200x = 0x6251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a2 := by simp only [t200x,plane_cat,List.length_append,t185xl,t199xl,t185x0,t185x1,t185x2,t199x0,t199x1,t199x2] <;> decide
private theorem t200x1 : plane 1 t200x = 0x488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114 := by simp only [t200x,plane_cat,List.length_append,t185xl,t199xl,t185x0,t185x1,t185x2,t199x0,t199x1,t199x2] <;> decide
private theorem t200x2 : plane 2 t200x = 0x0 := by simp only [t200x,plane_cat,List.length_append,t185xl,t199xl,t185x0,t185x1,t185x2,t199x0,t199x1,t199x2] <;> decide
private def t201x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t201xl : t201x.length = 26 := by decide
private theorem t201x0 : plane 0 t201x = 0x4a22a2 := by decide
private theorem t201x1 : plane 1 t201x = 0x1114888 := by decide
private theorem t201x2 : plane 2 t201x = 0x0 := by decide
private def t202x : List ℕ := t201x ++ t64x
private theorem t202xl : t202x.length = 51 := by simp only [t202x,plane_cat,List.length_append,t201xl,t64xl,t201x0,t201x1,t201x2,t64x0,t64x1,t64x2] <;> decide
private theorem t202x0 : plane 0 t202x = 0x8a8b444a22a2 := by simp only [t202x,plane_cat,List.length_append,t201xl,t64xl,t201x0,t201x1,t201x2,t64x0,t64x1,t64x2] <;> decide
private theorem t202x1 : plane 1 t202x = 0x5222229114888 := by simp only [t202x,plane_cat,List.length_append,t201xl,t64xl,t201x0,t201x1,t201x2,t64x0,t64x1,t64x2] <;> decide
private theorem t202x2 : plane 2 t202x = 0x0 := by simp only [t202x,plane_cat,List.length_append,t201xl,t64xl,t201x0,t201x1,t201x2,t64x0,t64x1,t64x2] <;> decide
private def t203x : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]
private theorem t203xl : t203x.length = 25 := by decide
private theorem t203x0 : plane 0 t203x = 0xa8a225 := by decide
private theorem t203x1 : plane 1 t203x = 0x223488 := by decide
private theorem t203x2 : plane 2 t203x = 0x0 := by decide
private def t204x : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t204xl : t204x.length = 25 := by decide
private theorem t204x0 : plane 0 t204x = 0x1148944 := by decide
private theorem t204x1 : plane 1 t204x = 0x452229 := by decide
private theorem t204x2 : plane 2 t204x = 0x0 := by decide
private def t205x : List ℕ := t203x ++ t204x
private theorem t205xl : t205x.length = 50 := by simp only [t205x,plane_cat,List.length_append,t203xl,t204xl,t203x0,t203x1,t203x2,t204x0,t204x1,t204x2] <;> decide
private theorem t205x0 : plane 0 t205x = 0x2291288a8a225 := by simp only [t205x,plane_cat,List.length_append,t203xl,t204xl,t203x0,t203x1,t203x2,t204x0,t204x1,t204x2] <;> decide
private theorem t205x1 : plane 1 t205x = 0x8a4452223488 := by simp only [t205x,plane_cat,List.length_append,t203xl,t204xl,t203x0,t203x1,t203x2,t204x0,t204x1,t204x2] <;> decide
private theorem t205x2 : plane 2 t205x = 0x0 := by simp only [t205x,plane_cat,List.length_append,t203xl,t204xl,t203x0,t203x1,t203x2,t204x0,t204x1,t204x2] <;> decide
private def t206x : List ℕ := t202x ++ t205x
private theorem t206xl : t206x.length = 101 := by simp only [t206x,plane_cat,List.length_append,t202xl,t205xl,t202x0,t202x1,t202x2,t205x0,t205x1,t205x2] <;> decide
private theorem t206x0 : plane 0 t206x = 0x114894454511288a8b444a22a2 := by simp only [t206x,plane_cat,List.length_append,t202xl,t205xl,t202x0,t202x1,t202x2,t205x0,t205x1,t205x2] <;> decide
private theorem t206x1 : plane 1 t206x = 0x452229111a445222229114888 := by simp only [t206x,plane_cat,List.length_append,t202xl,t205xl,t202x0,t202x1,t202x2,t205x0,t205x1,t205x2] <;> decide
private theorem t206x2 : plane 2 t206x = 0x0 := by simp only [t206x,plane_cat,List.length_append,t202xl,t205xl,t202x0,t202x1,t202x2,t205x0,t205x1,t205x2] <;> decide
private def t207x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t207xl : t207x.length = 26 := by decide
private theorem t207x0 : plane 0 t207x = 0x2288a8a := by decide
private theorem t207x1 : plane 1 t207x = 0x8a28a2 := by decide
private theorem t207x2 : plane 2 t207x = 0x0 := by decide
private def t208x : List ℕ := [0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]
private theorem t208xl : t208x.length = 25 := by decide
private theorem t208x0 : plane 0 t208x = 0x1288a8a := by decide
private theorem t208x1 : plane 1 t208x = 0x4528a2 := by decide
private theorem t208x2 : plane 2 t208x = 0x0 := by decide
private def t209x : List ℕ := t207x ++ t208x
private theorem t209xl : t209x.length = 51 := by simp only [t209x,plane_cat,List.length_append,t207xl,t208xl,t207x0,t207x1,t207x2,t208x0,t208x1,t208x2] <;> decide
private theorem t209x0 : plane 0 t209x = 0x4a22a2a288a8a := by simp only [t209x,plane_cat,List.length_append,t207xl,t208xl,t207x0,t207x1,t207x2,t208x0,t208x1,t208x2] <;> decide
private theorem t209x1 : plane 1 t209x = 0x114a2888a28a2 := by simp only [t209x,plane_cat,List.length_append,t207xl,t208xl,t207x0,t207x1,t207x2,t208x0,t208x1,t208x2] <;> decide
private theorem t209x2 : plane 2 t209x = 0x0 := by simp only [t209x,plane_cat,List.length_append,t207xl,t208xl,t207x0,t207x1,t207x2,t208x0,t208x1,t208x2] <;> decide
private def t210x : List ℕ := t70x ++ t81x
private theorem t210xl : t210x.length = 50 := by simp only [t210x,plane_cat,List.length_append,t70xl,t81xl,t70x0,t70x1,t70x2,t81x0,t81x1,t81x2] <;> decide
private theorem t210x0 : plane 0 t210x = 0x28b444a22a288 := by simp only [t210x,plane_cat,List.length_append,t70xl,t81xl,t70x0,t70x1,t70x2,t81x0,t81x1,t81x2] <;> decide
private theorem t210x1 : plane 1 t210x = 0x22229114888d2 := by simp only [t210x,plane_cat,List.length_append,t70xl,t81xl,t70x0,t70x1,t70x2,t81x0,t81x1,t81x2] <;> decide
private theorem t210x2 : plane 2 t210x = 0x0 := by simp only [t210x,plane_cat,List.length_append,t70xl,t81xl,t70x0,t70x1,t70x2,t81x0,t81x1,t81x2] <;> decide
private def t211x : List ℕ := t209x ++ t210x
private theorem t211xl : t211x.length = 101 := by simp only [t211x,plane_cat,List.length_append,t209xl,t210xl,t209x0,t209x1,t209x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x0 : plane 0 t211x = 0x145a2251151444a22a2a288a8a := by simp only [t211x,plane_cat,List.length_append,t209xl,t210xl,t209x0,t209x1,t209x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x1 : plane 1 t211x = 0x1111488a44469114a2888a28a2 := by simp only [t211x,plane_cat,List.length_append,t209xl,t210xl,t209x0,t209x1,t209x2,t210x0,t210x1,t210x2] <;> decide
private theorem t211x2 : plane 2 t211x = 0x0 := by simp only [t211x,plane_cat,List.length_append,t209xl,t210xl,t209x0,t209x1,t209x2,t210x0,t210x1,t210x2] <;> decide
private def t212x : List ℕ := t206x ++ t211x
private theorem t212xl : t212x.length = 202 := by simp only [t212x,plane_cat,List.length_append,t206xl,t211xl,t206x0,t206x1,t206x2,t211x0,t211x1,t211x2] <;> decide
private theorem t212x0 : plane 0 t212x = 0x28b444a22a288944545451151514894454511288a8b444a22a2 := by simp only [t212x,plane_cat,List.length_append,t206xl,t211xl,t206x0,t206x1,t206x2,t211x0,t211x1,t211x2] <;> decide
private theorem t212x1 : plane 1 t212x = 0x22229114888d22294511145144452229111a445222229114888 := by simp only [t212x,plane_cat,List.length_append,t206xl,t211xl,t206x0,t206x1,t206x2,t211x0,t211x1,t211x2] <;> decide
private theorem t212x2 : plane 2 t212x = 0x0 := by simp only [t212x,plane_cat,List.length_append,t206xl,t211xl,t206x0,t206x1,t206x2,t211x0,t211x1,t211x2] <;> decide
private def t213x : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0]
private theorem t213xl : t213x.length = 26 := by decide
private theorem t213x0 : plane 0 t213x = 0x444a22 := by decide
private theorem t213x1 : plane 1 t213x = 0x1291148 := by decide
private theorem t213x2 : plane 2 t213x = 0x0 := by decide
private def t214x : List ℕ := [1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0]
private theorem t214xl : t214x.length = 25 := by decide
private theorem t214x0 : plane 0 t214x = 0x251129 := by decide
private theorem t214x1 : plane 1 t214x = 0x88a444 := by decide
private theorem t214x2 : plane 2 t214x = 0x0 := by decide
private def t215x : List ℕ := t213x ++ t214x
private theorem t215xl : t215x.length = 51 := by simp only [t215x,plane_cat,List.length_append,t213xl,t214xl,t213x0,t213x1,t213x2,t214x0,t214x1,t214x2] <;> decide
private theorem t215x0 : plane 0 t215x = 0x9444a4444a22 := by simp only [t215x,plane_cat,List.length_append,t213xl,t214xl,t213x0,t213x1,t213x2,t214x0,t214x1,t214x2] <;> decide
private theorem t215x1 : plane 1 t215x = 0x2229111291148 := by simp only [t215x,plane_cat,List.length_append,t213xl,t214xl,t213x0,t213x1,t213x2,t214x0,t214x1,t214x2] <;> decide
private theorem t215x2 : plane 2 t215x = 0x0 := by simp only [t215x,plane_cat,List.length_append,t213xl,t214xl,t213x0,t213x1,t213x2,t214x0,t214x1,t214x2] <;> decide
private def t216x : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t216xl : t216x.length = 25 := by decide
private theorem t216x0 : plane 0 t216x = 0x1151688 := by decide
private theorem t216x1 : plane 1 t216x = 0x444452 := by decide
private theorem t216x2 : plane 2 t216x = 0x0 := by decide
private def t217x : List ℕ := t41x ++ t216x
private theorem t217xl : t217x.length = 50 := by simp only [t217x,plane_cat,List.length_append,t41xl,t216xl,t41x0,t41x1,t41x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x0 : plane 0 t217x = 0x22a2d11288a8b := by simp only [t217x,plane_cat,List.length_append,t41xl,t216xl,t41x0,t41x1,t41x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x1 : plane 1 t217x = 0x8888a4452222 := by simp only [t217x,plane_cat,List.length_append,t41xl,t216xl,t41x0,t41x1,t41x2,t216x0,t216x1,t216x2] <;> decide
private theorem t217x2 : plane 2 t217x = 0x0 := by simp only [t217x,plane_cat,List.length_append,t41xl,t216xl,t41x0,t41x1,t41x2,t216x0,t216x1,t216x2] <;> decide
private def t218x : List ℕ := t215x ++ t217x
private theorem t218xl : t218x.length = 101 := by simp only [t218x,plane_cat,List.length_append,t215xl,t217xl,t215x0,t215x1,t215x2,t217x0,t217x1,t217x2] <;> decide
private theorem t218x0 : plane 0 t218x = 0x115168894454589444a4444a22 := by simp only [t218x,plane_cat,List.length_append,t215xl,t217xl,t215x0,t215x1,t215x2,t217x0,t217x1,t217x2] <;> decide
private theorem t218x1 : plane 1 t218x = 0x4444522291112229111291148 := by simp only [t218x,plane_cat,List.length_append,t215xl,t217xl,t215x0,t215x1,t215x2,t217x0,t217x1,t217x2] <;> decide
private theorem t218x2 : plane 2 t218x = 0x0 := by simp only [t218x,plane_cat,List.length_append,t215xl,t217xl,t215x0,t215x1,t215x2,t217x0,t217x1,t217x2] <;> decide
private def t219x : List ℕ := t91x ++ t93x
private theorem t219xl : t219x.length = 50 := by simp only [t219x,plane_cat,List.length_append,t91xl,t93xl,t91x0,t91x1,t91x2,t93x0,t93x1,t93x2] <;> decide
private theorem t219x0 : plane 0 t219x = 0x1489445451128 := by simp only [t219x,plane_cat,List.length_append,t91xl,t93xl,t91x0,t91x1,t91x2,t93x0,t93x1,t93x2] <;> decide
private theorem t219x1 : plane 1 t219x = 0x52229111a445 := by simp only [t219x,plane_cat,List.length_append,t91xl,t93xl,t91x0,t91x1,t91x2,t93x0,t93x1,t93x2] <;> decide
private theorem t219x2 : plane 2 t219x = 0x0 := by simp only [t219x,plane_cat,List.length_append,t91xl,t93xl,t91x0,t91x1,t91x2,t93x0,t93x1,t93x2] <;> decide
private def t220x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private theorem t220xl : t220x.length = 25 := by decide
private theorem t220x0 : plane 0 t220x = 0x88a8a8 := by decide
private theorem t220x1 : plane 1 t220x = 0x528a22 := by decide
private theorem t220x2 : plane 2 t220x = 0x0 := by decide
private def t221x : List ℕ := t94x ++ t220x
private theorem t221xl : t221x.length = 50 := by simp only [t221x,plane_cat,List.length_append,t94xl,t220xl,t94x0,t94x1,t94x2,t220x0,t220x1,t220x2] <;> decide
private theorem t221x0 : plane 0 t221x = 0x1115151445454 := by simp only [t221x,plane_cat,List.length_append,t94xl,t220xl,t94x0,t94x1,t94x2,t220x0,t220x1,t220x2] <;> decide
private theorem t221x1 : plane 1 t221x = 0xa51444514511 := by simp only [t221x,plane_cat,List.length_append,t94xl,t220xl,t94x0,t94x1,t94x2,t220x0,t220x1,t220x2] <;> decide
private theorem t221x2 : plane 2 t221x = 0x0 := by simp only [t221x,plane_cat,List.length_append,t94xl,t220xl,t94x0,t94x1,t94x2,t220x0,t220x1,t220x2] <;> decide
private def t222x : List ℕ := t219x ++ t221x
private theorem t222xl : t222x.length = 100 := by simp only [t222x,plane_cat,List.length_append,t219xl,t221xl,t219x0,t219x1,t219x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x0 : plane 0 t222x = 0x4454545115151489445451128 := by simp only [t222x,plane_cat,List.length_append,t219xl,t221xl,t219x0,t219x1,t219x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x1 : plane 1 t222x = 0x294511145144452229111a445 := by simp only [t222x,plane_cat,List.length_append,t219xl,t221xl,t219x0,t219x1,t219x2,t221x0,t221x1,t221x2] <;> decide
private theorem t222x2 : plane 2 t222x = 0x0 := by simp only [t222x,plane_cat,List.length_append,t219xl,t221xl,t219x0,t219x1,t219x2,t221x0,t221x1,t221x2] <;> decide
private def t223x : List ℕ := t218x ++ t222x
private theorem t223xl : t223x.length = 201 := by simp only [t223x,plane_cat,List.length_append,t218xl,t222xl,t218x0,t218x1,t218x2,t222x0,t222x1,t222x2] <;> decide
private theorem t223x0 : plane 0 t223x = 0x88a8a8a22a2a291288a8a225115168894454589444a4444a22 := by simp only [t223x,plane_cat,List.length_append,t218xl,t222xl,t218x0,t218x1,t218x2,t222x0,t222x1,t222x2] <;> decide
private theorem t223x1 : plane 1 t223x = 0x528a2228a2888a4452223488a4444522291112229111291148 := by simp only [t223x,plane_cat,List.length_append,t218xl,t222xl,t218x0,t218x1,t218x2,t222x0,t222x1,t222x2] <;> decide
private theorem t223x2 : plane 2 t223x = 0x0 := by simp only [t223x,plane_cat,List.length_append,t218xl,t222xl,t218x0,t218x1,t218x2,t222x0,t222x1,t222x2] <;> decide
private def t224x : List ℕ := t212x ++ t223x
private theorem t224xl : t224x.length = 403 := by simp only [t224x,plane_cat,List.length_append,t212xl,t223xl,t212x0,t212x1,t212x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x0 : plane 0 t224x = 0x222a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2 := by simp only [t224x,plane_cat,List.length_append,t212xl,t223xl,t212x0,t212x1,t212x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x1 : plane 1 t224x = 0x14a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a445222229114888 := by simp only [t224x,plane_cat,List.length_append,t212xl,t223xl,t212x0,t212x1,t212x2,t223x0,t223x1,t223x2] <;> decide
private theorem t224x2 : plane 2 t224x = 0x0 := by simp only [t224x,plane_cat,List.length_append,t212xl,t223xl,t212x0,t212x1,t212x2,t223x0,t223x1,t223x2] <;> decide
private def t225x : List ℕ := t200x ++ t224x
private theorem t225xl : t225x.length = 806 := by simp only [t225x,plane_cat,List.length_append,t200xl,t224xl,t200x0,t200x1,t200x2,t224x0,t224x1,t224x2] <;> decide
private theorem t225x0 : plane 0 t225x = 0x111515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a2 := by simp only [t225x,plane_cat,List.length_append,t200xl,t224xl,t200x0,t200x1,t200x2,t224x0,t224x1,t224x2] <;> decide
private theorem t225x1 : plane 1 t225x = 0xa514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114 := by simp only [t225x,plane_cat,List.length_append,t200xl,t224xl,t200x0,t200x1,t200x2,t224x0,t224x1,t224x2] <;> decide
private theorem t225x2 : plane 2 t225x = 0x0 := by simp only [t225x,plane_cat,List.length_append,t200xl,t224xl,t200x0,t200x1,t200x2,t224x0,t224x1,t224x2] <;> decide
private def t226x : List ℕ := t175x ++ t225x
private theorem t226xl : t226x.length = 1612 := by simp only [t226x,plane_cat,List.length_append,t175xl,t225xl,t175x0,t175x1,t175x2,t225x0,t225x1,t225x2] <;> decide
private theorem t226x0 : plane 0 t226x = 0x44545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a := by simp only [t226x,plane_cat,List.length_append,t175xl,t225xl,t175x0,t175x1,t175x2,t225x0,t225x1,t225x2] <;> decide
private theorem t226x1 : plane 1 t226x = 0x294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a222 := by simp only [t226x,plane_cat,List.length_append,t175xl,t225xl,t175x0,t175x1,t175x2,t225x0,t225x1,t225x2] <;> decide
private theorem t226x2 : plane 2 t226x = 0x0 := by simp only [t226x,plane_cat,List.length_append,t175xl,t225xl,t175x0,t175x1,t175x2,t225x0,t225x1,t225x2] <;> decide
private def t227x : List ℕ := t122x ++ t226x
private theorem t227xl : t227x.length = 3224 := by simp only [t227x,plane_cat,List.length_append,t122xl,t226xl,t122x0,t122x1,t122x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x0 : plane 0 t227x = 0x44545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [t227x,plane_cat,List.length_append,t122xl,t226xl,t122x0,t122x1,t122x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x1 : plane 1 t227x = 0x294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [t227x,plane_cat,List.length_append,t122xl,t226xl,t122x0,t122x1,t122x2,t226x0,t226x1,t226x2] <;> decide
private theorem t227x2 : plane 2 t227x = 0x0 := by simp only [t227x,plane_cat,List.length_append,t122xl,t226xl,t122x0,t122x1,t122x2,t226x0,t226x1,t226x2] <;> decide
private def t228x : List ℕ := [1, 2]
private theorem t228xl : t228x.length = 2 := by decide
private theorem t228x0 : plane 0 t228x = 0x1 := by decide
private theorem t228x1 : plane 1 t228x = 0x2 := by decide
private theorem t228x2 : plane 2 t228x = 0x0 := by decide
private def g2 := t227x ++ t228x
private theorem g2l : g2.length = 3226 := by simp only [g2,plane_cat,List.length_append,t227xl,t228xl,t227x0,t227x1,t227x2,t228x0,t228x1,t228x2] <;> decide
private theorem g20 : plane 0 g2 = 0x144545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 := by simp only [g2,plane_cat,List.length_append,t227xl,t228xl,t227x0,t227x1,t227x2,t228x0,t228x1,t228x2] <;> decide
private theorem g21 : plane 1 g2 = 0x2294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 := by simp only [g2,plane_cat,List.length_append,t227xl,t228xl,t227x0,t227x1,t227x2,t228x0,t228x1,t228x2] <;> decide
private theorem g22 : plane 2 g2 = 0x0 := by simp only [g2,plane_cat,List.length_append,t227xl,t228xl,t227x0,t227x1,t227x2,t228x0,t228x1,t228x2] <;> decide
private def t229x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t229xl : t229x.length = 25 := by decide
private theorem t229x0 : plane 0 t229x = 0xa22a2a := by decide
private theorem t229x1 : plane 1 t229x = 0x28a288 := by decide
private theorem t229x2 : plane 2 t229x = 0x0 := by decide
private def t230x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t230xl : t230x.length = 25 := by decide
private theorem t230x0 : plane 0 t230x = 0x1445454 := by decide
private theorem t230x1 : plane 1 t230x = 0x1104511 := by decide
private theorem t230x2 : plane 2 t230x = 0x10000 := by decide
private def t231x : List ℕ := t229x ++ t230x
private theorem t231xl : t231x.length = 50 := by simp only [t231x,plane_cat,List.length_append,t229xl,t230xl,t229x0,t229x1,t229x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x0 : plane 0 t231x = 0x288a8a8a22a2a := by simp only [t231x,plane_cat,List.length_append,t229xl,t230xl,t229x0,t229x1,t229x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x1 : plane 1 t231x = 0x2208a2228a288 := by simp only [t231x,plane_cat,List.length_append,t229xl,t230xl,t229x0,t229x1,t229x2,t230x0,t230x1,t230x2] <;> decide
private theorem t231x2 : plane 2 t231x = 0x20000000000 := by simp only [t231x,plane_cat,List.length_append,t229xl,t230xl,t229x0,t229x1,t229x2,t230x0,t230x1,t230x2] <;> decide
private def t232x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0]
private theorem t232xl : t232x.length = 25 := by decide
private theorem t232x0 : plane 0 t232x = 0xa2a222 := by decide
private theorem t232x1 : plane 1 t232x = 0x288808 := by decide
private theorem t232x2 : plane 2 t232x = 0x80 := by decide
private def t233x : List ℕ := [3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t233xl : t233x.length = 24 := by decide
private theorem t233x0 : plane 0 t233x = 0x454511 := by decide
private theorem t233x1 : plane 1 t233x = 0x511145 := by decide
private theorem t233x2 : plane 2 t233x = 0x0 := by decide
private def t234x : List ℕ := t232x ++ t233x
private theorem t234xl : t234x.length = 49 := by simp only [t234x,plane_cat,List.length_append,t232xl,t233xl,t232x0,t232x1,t232x2,t233x0,t233x1,t233x2] <;> decide
private theorem t234x0 : plane 0 t234x = 0x8a8a22a2a222 := by simp only [t234x,plane_cat,List.length_append,t232xl,t233xl,t232x0,t232x1,t232x2,t233x0,t233x1,t233x2] <;> decide
private theorem t234x1 : plane 1 t234x = 0xa2228a288808 := by simp only [t234x,plane_cat,List.length_append,t232xl,t233xl,t232x0,t232x1,t232x2,t233x0,t233x1,t233x2] <;> decide
private theorem t234x2 : plane 2 t234x = 0x80 := by simp only [t234x,plane_cat,List.length_append,t232xl,t233xl,t232x0,t232x1,t232x2,t233x0,t233x1,t233x2] <;> decide
private def t235x : List ℕ := t231x ++ t234x
private theorem t235xl : t235x.length = 99 := by simp only [t235x,plane_cat,List.length_append,t231xl,t234xl,t231x0,t231x1,t231x2,t234x0,t234x1,t234x2] <;> decide
private theorem t235x0 : plane 0 t235x = 0x22a288a8a888a88a8a8a22a2a := by simp only [t235x,plane_cat,List.length_append,t231xl,t234xl,t231x0,t231x1,t231x2,t234x0,t234x1,t234x2] <;> decide
private theorem t235x1 : plane 1 t235x = 0x2888a28a22022208a2228a288 := by simp only [t235x,plane_cat,List.length_append,t231xl,t234xl,t231x0,t231x1,t231x2,t234x0,t234x1,t234x2] <;> decide
private theorem t235x2 : plane 2 t235x = 0x200020000000000 := by simp only [t235x,plane_cat,List.length_append,t231xl,t234xl,t231x0,t231x1,t231x2,t234x0,t234x1,t234x2] <;> decide
private def t236x : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t236xl : t236x.length = 25 := by decide
private theorem t236x0 : plane 0 t236x = 0x1151045 := by decide
private theorem t236x1 : plane 1 t236x = 0x444114 := by decide
private theorem t236x2 : plane 2 t236x = 0x400 := by decide
private def t237x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]
private theorem t237xl : t237x.length = 24 := by decide
private theorem t237x0 : plane 0 t237x = 0x8a8a88 := by decide
private theorem t237x1 : plane 1 t237x = 0x28a220 := by decide
private theorem t237x2 : plane 2 t237x = 0x2 := by decide
private def t238x : List ℕ := t236x ++ t237x
private theorem t238xl : t238x.length = 49 := by simp only [t238x,plane_cat,List.length_append,t236xl,t237xl,t236x0,t236x1,t236x2,t237x0,t237x1,t237x2] <;> decide
private theorem t238x0 : plane 0 t238x = 0x1151511151045 := by simp only [t238x,plane_cat,List.length_append,t236xl,t237xl,t236x0,t236x1,t236x2,t237x0,t237x1,t237x2] <;> decide
private theorem t238x1 : plane 1 t238x = 0x514440444114 := by simp only [t238x,plane_cat,List.length_append,t236xl,t237xl,t236x0,t236x1,t236x2,t237x0,t237x1,t237x2] <;> decide
private theorem t238x2 : plane 2 t238x = 0x4000400 := by simp only [t238x,plane_cat,List.length_append,t236xl,t237xl,t236x0,t236x1,t236x2,t237x0,t237x1,t237x2] <;> decide
private def t239x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t239xl : t239x.length = 25 := by decide
private theorem t239x0 : plane 0 t239x = 0x2a2a28 := by decide
private theorem t239x1 : plane 1 t239x = 0xa2888a := by decide
private theorem t239x2 : plane 2 t239x = 0x0 := by decide
private def t240x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t240xl : t240x.length = 24 := by decide
private theorem t240x0 : plane 0 t240x = 0x144515 := by decide
private theorem t240x1 : plane 1 t240x = 0x451444 := by decide
private theorem t240x2 : plane 2 t240x = 0x0 := by decide
private def t241x : List ℕ := t239x ++ t240x
private theorem t241xl : t241x.length = 49 := by simp only [t241x,plane_cat,List.length_append,t239xl,t240xl,t239x0,t239x1,t239x2,t240x0,t240x1,t240x2] <;> decide
private theorem t241x0 : plane 0 t241x = 0x288a2a2a2a28 := by simp only [t241x,plane_cat,List.length_append,t239xl,t240xl,t239x0,t239x1,t239x2,t240x0,t240x1,t240x2] <;> decide
private theorem t241x1 : plane 1 t241x = 0x8a2888a2888a := by simp only [t241x,plane_cat,List.length_append,t239xl,t240xl,t239x0,t239x1,t239x2,t240x0,t240x1,t240x2] <;> decide
private theorem t241x2 : plane 2 t241x = 0x0 := by simp only [t241x,plane_cat,List.length_append,t239xl,t240xl,t239x0,t239x1,t239x2,t240x0,t240x1,t240x2] <;> decide
private def t242x : List ℕ := t238x ++ t241x
private theorem t242xl : t242x.length = 98 := by simp only [t242x,plane_cat,List.length_append,t238xl,t241xl,t238x0,t238x1,t238x2,t241x0,t241x1,t241x2] <;> decide
private theorem t242x0 : plane 0 t242x = 0x511454545451151511151045 := by simp only [t242x,plane_cat,List.length_append,t238xl,t241xl,t238x0,t238x1,t238x2,t241x0,t241x1,t241x2] <;> decide
private theorem t242x1 : plane 1 t242x = 0x1145111451114514440444114 := by simp only [t242x,plane_cat,List.length_append,t238xl,t241xl,t238x0,t238x1,t238x2,t241x0,t241x1,t241x2] <;> decide
private theorem t242x2 : plane 2 t242x = 0x4000400 := by simp only [t242x,plane_cat,List.length_append,t238xl,t241xl,t238x0,t238x1,t238x2,t241x0,t241x1,t241x2] <;> decide
private def t243x : List ℕ := t235x ++ t242x
private theorem t243xl : t243x.length = 197 := by simp only [t243x,plane_cat,List.length_append,t235xl,t242xl,t235x0,t235x1,t235x2,t242x0,t242x1,t242x2] <;> decide
private theorem t243x0 : plane 0 t243x = 0x288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t243x,plane_cat,List.length_append,t235xl,t242xl,t235x0,t235x1,t235x2,t242x0,t242x1,t242x2] <;> decide
private theorem t243x1 : plane 1 t243x = 0x8a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t243x,plane_cat,List.length_append,t235xl,t242xl,t235x0,t235x1,t235x2,t242x0,t242x1,t242x2] <;> decide
private theorem t243x2 : plane 2 t243x = 0x20002000000000000200020000000000 := by simp only [t243x,plane_cat,List.length_append,t235xl,t242xl,t235x0,t235x1,t235x2,t242x0,t242x1,t242x2] <;> decide
private def t244x : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private theorem t244xl : t244x.length = 25 := by decide
private theorem t244x0 : plane 0 t244x = 0x511515 := by decide
private theorem t244x1 : plane 1 t244x = 0x1145144 := by decide
private theorem t244x2 : plane 2 t244x = 0x0 := by decide
private def t245x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t245xl : t245x.length = 24 := by decide
private theorem t245x0 : plane 0 t245x = 0x8a882a := by decide
private theorem t245x1 : plane 1 t245x = 0x222088 := by decide
private theorem t245x2 : plane 2 t245x = 0x200 := by decide
private def t246x : List ℕ := t244x ++ t245x
private theorem t246xl : t246x.length = 49 := by simp only [t246x,plane_cat,List.length_append,t244xl,t245xl,t244x0,t244x1,t244x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x0 : plane 0 t246x = 0x1151054511515 := by simp only [t246x,plane_cat,List.length_append,t244xl,t245xl,t244x0,t244x1,t244x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x1 : plane 1 t246x = 0x444111145144 := by simp only [t246x,plane_cat,List.length_append,t244xl,t245xl,t244x0,t244x1,t244x2,t245x0,t245x1,t245x2] <;> decide
private theorem t246x2 : plane 2 t246x = 0x400000000 := by simp only [t246x,plane_cat,List.length_append,t244xl,t245xl,t244x0,t244x1,t244x2,t245x0,t245x1,t245x2] <;> decide
private def t247x : List ℕ := [0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem t247xl : t247x.length = 25 := by decide
private theorem t247x0 : plane 0 t247x = 0x8a8a88 := by decide
private theorem t247x1 : plane 1 t247x = 0x28a220 := by decide
private theorem t247x2 : plane 2 t247x = 0x2 := by decide
private def t248x : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t248xl : t248x.length = 24 := by decide
private theorem t248x0 : plane 0 t248x = 0x151514 := by decide
private theorem t248x1 : plane 1 t248x = 0x514445 := by decide
private theorem t248x2 : plane 2 t248x = 0x0 := by decide
private def t249x : List ℕ := t247x ++ t248x
private theorem t249xl : t249x.length = 49 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x0 : plane 0 t249x = 0x2a2a288a8a88 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x1 : plane 1 t249x = 0xa2888a28a220 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private theorem t249x2 : plane 2 t249x = 0x2 := by simp only [t249x,plane_cat,List.length_append,t247xl,t248xl,t247x0,t247x1,t247x2,t248x0,t248x1,t248x2] <;> decide
private def t250x : List ℕ := t246x ++ t249x
private theorem t250xl : t250x.length = 98 := by simp only [t250x,plane_cat,List.length_append,t246xl,t249xl,t246x0,t246x1,t246x2,t249x0,t249x1,t249x2] <;> decide
private theorem t250x0 : plane 0 t250x = 0x545451151511151054511515 := by simp only [t250x,plane_cat,List.length_append,t246xl,t249xl,t246x0,t246x1,t246x2,t249x0,t249x1,t249x2] <;> decide
private theorem t250x1 : plane 1 t250x = 0x1451114514440444111145144 := by simp only [t250x,plane_cat,List.length_append,t246xl,t249xl,t246x0,t246x1,t246x2,t249x0,t249x1,t249x2] <;> decide
private theorem t250x2 : plane 2 t250x = 0x4000400000000 := by simp only [t250x,plane_cat,List.length_append,t246xl,t249xl,t246x0,t246x1,t246x2,t249x0,t249x1,t249x2] <;> decide
private def t251x : List ℕ := [1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem t251xl : t251x.length = 25 := by decide
private theorem t251x0 : plane 0 t251x = 0x445441 := by decide
private theorem t251x1 : plane 1 t251x = 0x1011104 := by decide
private theorem t251x2 : plane 2 t251x = 0x100010 := by decide
private def t252x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t252xl : t252x.length = 24 := by decide
private theorem t252x0 : plane 0 t252x = 0xa22a2a := by decide
private theorem t252x1 : plane 1 t252x = 0x28a288 := by decide
private theorem t252x2 : plane 2 t252x = 0x0 := by decide
private def t253x : List ℕ := t251x ++ t252x
private theorem t253xl : t253x.length = 49 := by simp only [t253x,plane_cat,List.length_append,t251xl,t252xl,t251x0,t251x1,t251x2,t252x0,t252x1,t252x2] <;> decide
private theorem t253x0 : plane 0 t253x = 0x1445454445441 := by simp only [t253x,plane_cat,List.length_append,t251xl,t252xl,t251x0,t251x1,t251x2,t252x0,t252x1,t252x2] <;> decide
private theorem t253x1 : plane 1 t253x = 0x514511011104 := by simp only [t253x,plane_cat,List.length_append,t251xl,t252xl,t251x0,t251x1,t251x2,t252x0,t252x1,t252x2] <;> decide
private theorem t253x2 : plane 2 t253x = 0x100010 := by simp only [t253x,plane_cat,List.length_append,t251xl,t252xl,t251x0,t251x1,t251x2,t252x0,t252x1,t252x2] <;> decide
private def t254x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t254xl : t254x.length = 25 := by decide
private theorem t254x0 : plane 0 t254x = 0x88a8a8 := by decide
private theorem t254x1 : plane 1 t254x = 0x208a22 := by decide
private theorem t254x2 : plane 2 t254x = 0x20000 := by decide
private def t255x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]
private theorem t255xl : t255x.length = 24 := by decide
private theorem t255x0 : plane 0 t255x = 0x454445 := by decide
private theorem t255x1 : plane 1 t255x = 0x511011 := by decide
private theorem t255x2 : plane 2 t255x = 0x100 := by decide
private def t256x : List ℕ := t254x ++ t255x
private theorem t256xl : t256x.length = 49 := by simp only [t256x,plane_cat,List.length_append,t254xl,t255xl,t254x0,t254x1,t254x2,t255x0,t255x1,t255x2] <;> decide
private theorem t256x0 : plane 0 t256x = 0x8a888a88a8a8 := by simp only [t256x,plane_cat,List.length_append,t254xl,t255xl,t254x0,t254x1,t254x2,t255x0,t255x1,t255x2] <;> decide
private theorem t256x1 : plane 1 t256x = 0xa22022208a22 := by simp only [t256x,plane_cat,List.length_append,t254xl,t255xl,t254x0,t254x1,t254x2,t255x0,t255x1,t255x2] <;> decide
private theorem t256x2 : plane 2 t256x = 0x200020000 := by simp only [t256x,plane_cat,List.length_append,t254xl,t255xl,t254x0,t254x1,t254x2,t255x0,t255x1,t255x2] <;> decide
private def t257x : List ℕ := t253x ++ t256x
private theorem t257xl : t257x.length = 98 := by simp only [t257x,plane_cat,List.length_append,t253xl,t256xl,t253x0,t253x1,t253x2,t256x0,t256x1,t256x2] <;> decide
private theorem t257x0 : plane 0 t257x = 0x1151115115151445454445441 := by simp only [t257x,plane_cat,List.length_append,t253xl,t256xl,t253x0,t253x1,t253x2,t256x0,t256x1,t256x2] <;> decide
private theorem t257x1 : plane 1 t257x = 0x1444044411444514511011104 := by simp only [t257x,plane_cat,List.length_append,t253xl,t256xl,t253x0,t253x1,t253x2,t256x0,t256x1,t256x2] <;> decide
private theorem t257x2 : plane 2 t257x = 0x400040000000000100010 := by simp only [t257x,plane_cat,List.length_append,t253xl,t256xl,t253x0,t253x1,t253x2,t256x0,t256x1,t256x2] <;> decide
private def t258x : List ℕ := t250x ++ t257x
private theorem t258xl : t258x.length = 196 := by simp only [t258x,plane_cat,List.length_append,t250xl,t257xl,t250x0,t250x1,t250x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x0 : plane 0 t258x = 0x4544454454545115151115104545451151511151054511515 := by simp only [t258x,plane_cat,List.length_append,t250xl,t257xl,t250x0,t250x1,t250x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x1 : plane 1 t258x = 0x5110111045111451444044411451114514440444111145144 := by simp only [t258x,plane_cat,List.length_append,t250xl,t257xl,t250x0,t250x1,t250x2,t257x0,t257x1,t257x2] <;> decide
private theorem t258x2 : plane 2 t258x = 0x1000100000000000400040000000000004000400000000 := by simp only [t258x,plane_cat,List.length_append,t250xl,t257xl,t250x0,t250x1,t250x2,t257x0,t257x1,t257x2] <;> decide
private def t259x : List ℕ := t243x ++ t258x
private theorem t259xl : t259x.length = 393 := by simp only [t259x,plane_cat,List.length_append,t243xl,t258xl,t243x0,t243x1,t243x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x0 : plane 0 t259x = 0x8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t259x,plane_cat,List.length_append,t243xl,t258xl,t243x0,t243x1,t243x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x1 : plane 1 t259x = 0xa22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t259x,plane_cat,List.length_append,t243xl,t258xl,t243x0,t243x1,t243x2,t258x0,t258x1,t258x2] <;> decide
private theorem t259x2 : plane 2 t259x = 0x20002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t259x,plane_cat,List.length_append,t243xl,t258xl,t243x0,t243x1,t243x2,t258x0,t258x1,t258x2] <;> decide
private def t260x : List ℕ := [1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t260xl : t260x.length = 25 := by decide
private theorem t260x0 : plane 0 t260x = 0x1151445 := by decide
private theorem t260x1 : plane 1 t260x = 0x1444514 := by decide
private theorem t260x2 : plane 2 t260x = 0x0 := by decide
private def t261x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0]
private theorem t261xl : t261x.length = 25 := by decide
private theorem t261x0 : plane 0 t261x = 0x222a22 := by decide
private theorem t261x1 : plane 1 t261x = 0x808880 := by decide
private theorem t261x2 : plane 2 t261x = 0x80008 := by decide
private def t262x : List ℕ := t260x ++ t261x
private theorem t262xl : t262x.length = 50 := by simp only [t262x,plane_cat,List.length_append,t260xl,t261xl,t260x0,t260x1,t260x2,t261x0,t261x1,t261x2] <;> decide
private theorem t262x0 : plane 0 t262x = 0x445445151445 := by simp only [t262x,plane_cat,List.length_append,t260xl,t261xl,t260x0,t260x1,t260x2,t261x0,t261x1,t261x2] <;> decide
private theorem t262x1 : plane 1 t262x = 0x1011101444514 := by simp only [t262x,plane_cat,List.length_append,t260xl,t261xl,t260x0,t260x1,t260x2,t261x0,t261x1,t261x2] <;> decide
private theorem t262x2 : plane 2 t262x = 0x100010000000 := by simp only [t262x,plane_cat,List.length_append,t260xl,t261xl,t260x0,t260x1,t260x2,t261x0,t261x1,t261x2] <;> decide
private def t263x : List ℕ := [1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]
private theorem t263xl : t263x.length = 25 := by decide
private theorem t263x0 : plane 0 t263x = 0x1151115 := by decide
private theorem t263x1 : plane 1 t263x = 0x440404 := by decide
private theorem t263x2 : plane 2 t263x = 0x4040 := by decide
private def t264x : List ℕ := [0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1]
private theorem t264xl : t264x.length = 24 := by decide
private theorem t264x0 : plane 0 t264x = 0x88a88a := by decide
private theorem t264x1 : plane 1 t264x = 0x22202 := by decide
private theorem t264x2 : plane 2 t264x = 0x200020 := by decide
private def t265x : List ℕ := t263x ++ t264x
private theorem t265xl : t265x.length = 49 := by simp only [t265x,plane_cat,List.length_append,t263xl,t264xl,t263x0,t263x1,t263x2,t264x0,t264x1,t264x2] <;> decide
private theorem t265x0 : plane 0 t265x = 0x1115115151115 := by simp only [t265x,plane_cat,List.length_append,t263xl,t264xl,t263x0,t263x1,t263x2,t264x0,t264x1,t264x2] <;> decide
private theorem t265x1 : plane 1 t265x = 0x44404440404 := by simp only [t265x,plane_cat,List.length_append,t263xl,t264xl,t263x0,t263x1,t263x2,t264x0,t264x1,t264x2] <;> decide
private theorem t265x2 : plane 2 t265x = 0x400040004040 := by simp only [t265x,plane_cat,List.length_append,t263xl,t264xl,t263x0,t263x1,t263x2,t264x0,t264x1,t264x2] <;> decide
private def t266x : List ℕ := t262x ++ t265x
private theorem t266xl : t266x.length = 99 := by simp only [t266x,plane_cat,List.length_append,t262xl,t265xl,t262x0,t262x1,t262x2,t265x0,t265x1,t265x2] <;> decide
private theorem t266x0 : plane 0 t266x = 0x4454454544454445445151445 := by simp only [t266x,plane_cat,List.length_append,t262xl,t265xl,t262x0,t262x1,t262x2,t265x0,t265x1,t265x2] <;> decide
private theorem t266x1 : plane 1 t266x = 0x111011101011011101444514 := by simp only [t266x,plane_cat,List.length_append,t262xl,t265xl,t262x0,t262x1,t262x2,t265x0,t265x1,t265x2] <;> decide
private theorem t266x2 : plane 2 t266x = 0x1000100010100100010000000 := by simp only [t266x,plane_cat,List.length_append,t262xl,t265xl,t262x0,t262x1,t262x2,t265x0,t265x1,t265x2] <;> decide
private def t267x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0]
private theorem t267xl : t267x.length = 25 := by decide
private theorem t267x0 : plane 0 t267x = 0xa888a8 := by decide
private theorem t267x1 : plane 1 t267x = 0x202022 := by decide
private theorem t267x2 : plane 2 t267x = 0x20200 := by decide
private def t268x : List ℕ := [2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t268xl : t268x.length = 24 := by decide
private theorem t268x0 : plane 0 t268x = 0x514454 := by decide
private theorem t268x1 : plane 1 t268x = 0x445145 := by decide
private theorem t268x2 : plane 2 t268x = 0x0 := by decide
private def t269x : List ℕ := t267x ++ t268x
private theorem t269xl : t269x.length = 49 := by simp only [t269x,plane_cat,List.length_append,t267xl,t268xl,t267x0,t267x1,t267x2,t268x0,t268x1,t268x2] <;> decide
private theorem t269x0 : plane 0 t269x = 0xa288a8a888a8 := by simp only [t269x,plane_cat,List.length_append,t267xl,t268xl,t267x0,t267x1,t267x2,t268x0,t268x1,t268x2] <;> decide
private theorem t269x1 : plane 1 t269x = 0x88a28a202022 := by simp only [t269x,plane_cat,List.length_append,t267xl,t268xl,t267x0,t267x1,t267x2,t268x0,t268x1,t268x2] <;> decide
private theorem t269x2 : plane 2 t269x = 0x20200 := by simp only [t269x,plane_cat,List.length_append,t267xl,t268xl,t267x0,t267x1,t267x2,t268x0,t268x1,t268x2] <;> decide
private def t270x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1]
private theorem t270xl : t270x.length = 25 := by decide
private theorem t270x0 : plane 0 t270x = 0x1151151 := by decide
private theorem t270x1 : plane 1 t270x = 0x114514 := by decide
private theorem t270x2 : plane 2 t270x = 0x400000 := by decide
private def t271x : List ℕ := [0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t271xl : t271x.length = 24 := by decide
private theorem t271x0 : plane 0 t271x = 0xa888a8 := by decide
private theorem t271x1 : plane 1 t271x = 0x220222 := by decide
private theorem t271x2 : plane 2 t271x = 0x2000 := by decide
private def t272x : List ℕ := t270x ++ t271x
private theorem t272xl : t272x.length = 49 := by simp only [t272x,plane_cat,List.length_append,t270xl,t271xl,t270x0,t270x1,t270x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x0 : plane 0 t272x = 0x1511151151151 := by simp only [t272x,plane_cat,List.length_append,t270xl,t271xl,t270x0,t270x1,t270x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x1 : plane 1 t272x = 0x440444114514 := by simp only [t272x,plane_cat,List.length_append,t270xl,t271xl,t270x0,t270x1,t270x2,t271x0,t271x1,t271x2] <;> decide
private theorem t272x2 : plane 2 t272x = 0x4000400000 := by simp only [t272x,plane_cat,List.length_append,t270xl,t271xl,t270x0,t270x1,t270x2,t271x0,t271x1,t271x2] <;> decide
private def t273x : List ℕ := t269x ++ t272x
private theorem t273xl : t273x.length = 98 := by simp only [t273x,plane_cat,List.length_append,t269xl,t272xl,t269x0,t269x1,t269x2,t272x0,t272x1,t272x2] <;> decide
private theorem t273x0 : plane 0 t273x = 0x2a222a22a22a2a288a8a888a8 := by simp only [t273x,plane_cat,List.length_append,t269xl,t272xl,t269x0,t269x1,t269x2,t272x0,t272x1,t272x2] <;> decide
private theorem t273x1 : plane 1 t273x = 0x880888228a2888a28a202022 := by simp only [t273x,plane_cat,List.length_append,t269xl,t272xl,t269x0,t269x1,t269x2,t272x0,t272x1,t272x2] <;> decide
private theorem t273x2 : plane 2 t273x = 0x8000800000000000020200 := by simp only [t273x,plane_cat,List.length_append,t269xl,t272xl,t269x0,t269x1,t269x2,t272x0,t272x1,t272x2] <;> decide
private def t274x : List ℕ := t266x ++ t273x
private theorem t274xl : t274x.length = 197 := by simp only [t274x,plane_cat,List.length_append,t266xl,t273xl,t266x0,t266x1,t266x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x0 : plane 0 t274x = 0x15111511511515144545444544454454544454445445151445 := by simp only [t274x,plane_cat,List.length_append,t266xl,t273xl,t266x0,t266x1,t266x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x1 : plane 1 t274x = 0x4404441145144451451010110111011101011011101444514 := by simp only [t274x,plane_cat,List.length_append,t266xl,t273xl,t266x0,t266x1,t266x2,t273x0,t273x1,t273x2] <;> decide
private theorem t274x2 : plane 2 t274x = 0x40004000000000000101001000100010100100010000000 := by simp only [t274x,plane_cat,List.length_append,t266xl,t273xl,t266x0,t266x1,t266x2,t273x0,t273x1,t273x2] <;> decide
private def t275x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]
private theorem t275xl : t275x.length = 25 := by decide
private theorem t275x0 : plane 0 t275x = 0xa288a8 := by decide
private theorem t275x1 : plane 1 t275x = 0x88a28a := by decide
private theorem t275x2 : plane 2 t275x = 0x0 := by decide
private def t276x : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t276xl : t276x.length = 24 := by decide
private theorem t276x0 : plane 0 t276x = 0x441151 := by decide
private theorem t276x1 : plane 1 t276x = 0x104514 := by decide
private theorem t276x2 : plane 2 t276x = 0x10000 := by decide
private def t277x : List ℕ := t275x ++ t276x
private theorem t277xl : t277x.length = 49 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x0 : plane 0 t277x = 0x8822a2a288a8 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x1 : plane 1 t277x = 0x208a2888a28a := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private theorem t277x2 : plane 2 t277x = 0x20000000000 := by simp only [t277x,plane_cat,List.length_append,t275xl,t276xl,t275x0,t275x1,t275x2,t276x0,t276x1,t276x2] <;> decide
private def t278x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t278xl : t278x.length = 25 := by decide
private theorem t278x0 : plane 0 t278x = 0x1454445 := by decide
private theorem t278x1 : plane 1 t278x = 0x511011 := by decide
private theorem t278x2 : plane 2 t278x = 0x100 := by decide
private def t279x : List ℕ := [0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]
private theorem t279xl : t279x.length = 24 := by decide
private theorem t279x0 : plane 0 t279x = 0x8a8a22 := by decide
private theorem t279x1 : plane 1 t279x = 0xa2228a := by decide
private theorem t279x2 : plane 2 t279x = 0x0 := by decide
private def t280x : List ℕ := t278x ++ t279x
private theorem t280xl : t280x.length = 49 := by simp only [t280x,plane_cat,List.length_append,t278xl,t279xl,t278x0,t278x1,t278x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x0 : plane 0 t280x = 0x1151445454445 := by simp only [t280x,plane_cat,List.length_append,t278xl,t279xl,t278x0,t278x1,t278x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x1 : plane 1 t280x = 0x1444514511011 := by simp only [t280x,plane_cat,List.length_append,t278xl,t279xl,t278x0,t278x1,t278x2,t279x0,t279x1,t279x2] <;> decide
private theorem t280x2 : plane 2 t280x = 0x100 := by simp only [t280x,plane_cat,List.length_append,t278xl,t279xl,t278x0,t278x1,t278x2,t279x0,t279x1,t279x2] <;> decide
private def t281x : List ℕ := t277x ++ t280x
private theorem t281xl : t281x.length = 98 := by simp only [t281x,plane_cat,List.length_append,t277xl,t280xl,t277x0,t277x1,t277x2,t280x0,t280x1,t280x2] <;> decide
private theorem t281x0 : plane 0 t281x = 0x22a288a8a888a8822a2a288a8 := by simp only [t281x,plane_cat,List.length_append,t277xl,t280xl,t277x0,t277x1,t277x2,t280x0,t280x1,t280x2] <;> decide
private theorem t281x1 : plane 1 t281x = 0x2888a28a22022208a2888a28a := by simp only [t281x,plane_cat,List.length_append,t277xl,t280xl,t277x0,t277x1,t277x2,t280x0,t280x1,t280x2] <;> decide
private theorem t281x2 : plane 2 t281x = 0x200020000000000 := by simp only [t281x,plane_cat,List.length_append,t277xl,t280xl,t277x0,t277x1,t277x2,t280x0,t280x1,t280x2] <;> decide
private def t282x : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0]
private theorem t282xl : t282x.length = 25 := by decide
private theorem t282x0 : plane 0 t282x = 0x228a8a := by decide
private theorem t282x1 : plane 1 t282x = 0x8a2228 := by decide
private theorem t282x2 : plane 2 t282x = 0x0 := by decide
private def t283x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0]
private theorem t283xl : t283x.length = 24 := by decide
private theorem t283x0 : plane 0 t283x = 0x454545 := by decide
private theorem t283x1 : plane 1 t283x = 0x145111 := by decide
private theorem t283x2 : plane 2 t283x = 0x0 := by decide
private def t284x : List ℕ := t282x ++ t283x
private theorem t284xl : t284x.length = 49 := by simp only [t284x,plane_cat,List.length_append,t282xl,t283xl,t282x0,t282x1,t282x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x0 : plane 0 t284x = 0x8a8a8a228a8a := by simp only [t284x,plane_cat,List.length_append,t282xl,t283xl,t282x0,t282x1,t282x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x1 : plane 1 t284x = 0x28a2228a2228 := by simp only [t284x,plane_cat,List.length_append,t282xl,t283xl,t282x0,t282x1,t282x2,t283x0,t283x1,t283x2] <;> decide
private theorem t284x2 : plane 2 t284x = 0x0 := by simp only [t284x,plane_cat,List.length_append,t282xl,t283xl,t282x0,t282x1,t282x2,t283x0,t283x1,t283x2] <;> decide
private def t285x : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t285xl : t285x.length = 25 := by decide
private theorem t285x0 : plane 0 t285x = 0x1441514 := by decide
private theorem t285x1 : plane 1 t285x = 0x1104445 := by decide
private theorem t285x2 : plane 2 t285x = 0x10000 := by decide
private def t286x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1]
private theorem t286xl : t286x.length = 24 := by decide
private theorem t286x0 : plane 0 t286x = 0xa2a222 := by decide
private theorem t286x1 : plane 1 t286x = 0x288808 := by decide
private theorem t286x2 : plane 2 t286x = 0x80 := by decide
private def t287x : List ℕ := t285x ++ t286x
private theorem t287xl : t287x.length = 49 := by simp only [t287x,plane_cat,List.length_append,t285xl,t286xl,t285x0,t285x1,t285x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x0 : plane 0 t287x = 0x1454445441514 := by simp only [t287x,plane_cat,List.length_append,t285xl,t286xl,t285x0,t285x1,t285x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x1 : plane 1 t287x = 0x511011104445 := by simp only [t287x,plane_cat,List.length_append,t285xl,t286xl,t285x0,t285x1,t285x2,t286x0,t286x1,t286x2] <;> decide
private theorem t287x2 : plane 2 t287x = 0x100010000 := by simp only [t287x,plane_cat,List.length_append,t285xl,t286xl,t285x0,t285x1,t285x2,t286x0,t286x1,t286x2] <;> decide
private def t288x : List ℕ := t284x ++ t287x
private theorem t288xl : t288x.length = 98 := by simp only [t288x,plane_cat,List.length_append,t284xl,t287xl,t284x0,t284x1,t284x2,t287x0,t287x1,t287x2] <;> decide
private theorem t288x0 : plane 0 t288x = 0x28a888a882a288a8a8a228a8a := by simp only [t288x,plane_cat,List.length_append,t284xl,t287xl,t284x0,t284x1,t284x2,t287x0,t287x1,t287x2] <;> decide
private theorem t288x1 : plane 1 t288x = 0xa2202220888a28a2228a2228 := by simp only [t288x,plane_cat,List.length_append,t284xl,t287xl,t284x0,t284x1,t284x2,t287x0,t287x1,t287x2] <;> decide
private theorem t288x2 : plane 2 t288x = 0x200020000000000000000 := by simp only [t288x,plane_cat,List.length_append,t284xl,t287xl,t284x0,t284x1,t284x2,t287x0,t287x1,t287x2] <;> decide
private def t289x : List ℕ := t281x ++ t288x
private theorem t289xl : t289x.length = 196 := by simp only [t289x,plane_cat,List.length_append,t281xl,t288xl,t281x0,t281x1,t281x2,t288x0,t288x1,t288x2] <;> decide
private theorem t289x0 : plane 0 t289x = 0xa2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8 := by simp only [t289x,plane_cat,List.length_append,t281xl,t288xl,t281x0,t281x1,t281x2,t288x0,t288x1,t288x2] <;> decide
private theorem t289x1 : plane 1 t289x = 0x2888088822228a2888a2888a2888a28a22022208a2888a28a := by simp only [t289x,plane_cat,List.length_append,t281xl,t288xl,t281x0,t281x1,t281x2,t288x0,t288x1,t288x2] <;> decide
private theorem t289x2 : plane 2 t289x = 0x800080000000000000000000000000200020000000000 := by simp only [t289x,plane_cat,List.length_append,t281xl,t288xl,t281x0,t281x1,t281x2,t288x0,t288x1,t288x2] <;> decide
private def t290x : List ℕ := t274x ++ t289x
private theorem t290xl : t290x.length = 393 := by simp only [t290x,plane_cat,List.length_append,t274xl,t289xl,t274x0,t274x1,t274x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x0 : plane 0 t290x = 0x145444544151445454511454545451151511151045454511515111511511515144545444544454454544454445445151445 := by simp only [t290x,plane_cat,List.length_append,t274xl,t289xl,t274x0,t274x1,t274x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x1 : plane 1 t290x = 0x51101110444514511145111451114514440444114511145144404441145144451451010110111011101011011101444514 := by simp only [t290x,plane_cat,List.length_append,t274xl,t289xl,t274x0,t274x1,t274x2,t289x0,t289x1,t289x2] <;> decide
private theorem t290x2 : plane 2 t290x = 0x10001000000000000000000000000004000400000000000040004000000000000101001000100010100100010000000 := by simp only [t290x,plane_cat,List.length_append,t274xl,t289xl,t274x0,t274x1,t274x2,t289x0,t289x1,t289x2] <;> decide
private def t291x : List ℕ := t259x ++ t290x
private theorem t291xl : t291x.length = 786 := by simp only [t291x,plane_cat,List.length_append,t259xl,t290xl,t259x0,t259x1,t259x2,t290x0,t290x1,t290x2] <;> decide
private theorem t291x0 : plane 0 t291x = 0x28a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t291x,plane_cat,List.length_append,t259xl,t290xl,t259x0,t259x1,t259x2,t290x0,t290x1,t290x2] <;> decide
private theorem t291x1 : plane 1 t291x = 0xa2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t291x,plane_cat,List.length_append,t259xl,t290xl,t259x0,t259x1,t259x2,t290x0,t290x1,t290x2] <;> decide
private theorem t291x2 : plane 2 t291x = 0x2000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t291x,plane_cat,List.length_append,t259xl,t290xl,t259x0,t259x1,t259x2,t290x0,t290x1,t290x2] <;> decide
private def t292x : List ℕ := t189x ++ t236x
private theorem t292xl : t292x.length = 50 := by simp only [t292x,plane_cat,List.length_append,t189xl,t236xl,t189x0,t189x1,t189x2,t236x0,t236x1,t236x2] <;> decide
private theorem t292x0 : plane 0 t292x = 0x22a208a8a8a22 := by simp only [t292x,plane_cat,List.length_append,t189xl,t236xl,t189x0,t189x1,t189x2,t236x0,t236x1,t236x2] <;> decide
private theorem t292x1 : plane 1 t292x = 0x888228a2228a := by simp only [t292x,plane_cat,List.length_append,t189xl,t236xl,t189x0,t189x1,t189x2,t236x0,t236x1,t236x2] <;> decide
private theorem t292x2 : plane 2 t292x = 0x800000000 := by simp only [t292x,plane_cat,List.length_append,t189xl,t236xl,t189x0,t189x1,t189x2,t236x0,t236x1,t236x2] <;> decide
private def t293x : List ℕ := [2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0]
private theorem t293xl : t293x.length = 24 := by decide
private theorem t293x0 : plane 0 t293x = 0x151514 := by decide
private theorem t293x1 : plane 1 t293x = 0x114445 := by decide
private theorem t293x2 : plane 2 t293x = 0x400000 := by decide
private def t294x : List ℕ := t247x ++ t293x
private theorem t294xl : t294x.length = 49 := by simp only [t294x,plane_cat,List.length_append,t247xl,t293xl,t247x0,t247x1,t247x2,t293x0,t293x1,t293x2] <;> decide
private theorem t294x0 : plane 0 t294x = 0x2a2a288a8a88 := by simp only [t294x,plane_cat,List.length_append,t247xl,t293xl,t247x0,t247x1,t247x2,t293x0,t293x1,t293x2] <;> decide
private theorem t294x1 : plane 1 t294x = 0x22888a28a220 := by simp only [t294x,plane_cat,List.length_append,t247xl,t293xl,t247x0,t247x1,t247x2,t293x0,t293x1,t293x2] <;> decide
private theorem t294x2 : plane 2 t294x = 0x800000000002 := by simp only [t294x,plane_cat,List.length_append,t247xl,t293xl,t247x0,t247x1,t247x2,t293x0,t293x1,t293x2] <;> decide
private def t295x : List ℕ := t292x ++ t294x
private theorem t295xl : t295x.length = 99 := by simp only [t295x,plane_cat,List.length_append,t292xl,t294xl,t292x0,t292x1,t292x2,t294x0,t294x1,t294x2] <;> decide
private theorem t295x0 : plane 0 t295x = 0xa8a8a22a2a222a208a8a8a22 := by simp only [t295x,plane_cat,List.length_append,t292xl,t294xl,t292x0,t292x1,t292x2,t294x0,t294x1,t294x2] <;> decide
private theorem t295x1 : plane 1 t295x = 0x8a2228a28880888228a2228a := by simp only [t295x,plane_cat,List.length_append,t292xl,t294xl,t292x0,t292x1,t292x2,t294x0,t294x1,t294x2] <;> decide
private theorem t295x2 : plane 2 t295x = 0x2000000000008000800000000 := by simp only [t295x,plane_cat,List.length_append,t292xl,t294xl,t292x0,t292x1,t292x2,t294x0,t294x1,t294x2] <;> decide
private def t296x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]
private theorem t296xl : t296x.length = 25 := by decide
private theorem t296x0 : plane 0 t296x = 0x1511151 := by decide
private theorem t296x1 : plane 1 t296x = 0x440444 := by decide
private theorem t296x2 : plane 2 t296x = 0x4000 := by decide
private def t297x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]
private theorem t297xl : t297x.length = 24 := by decide
private theorem t297x0 : plane 0 t297x = 0xa288a8 := by decide
private theorem t297x1 : plane 1 t297x = 0x88a28a := by decide
private theorem t297x2 : plane 2 t297x = 0x0 := by decide
private def t298x : List ℕ := t296x ++ t297x
private theorem t298xl : t298x.length = 49 := by simp only [t298x,plane_cat,List.length_append,t296xl,t297xl,t296x0,t296x1,t296x2,t297x0,t297x1,t297x2] <;> decide
private theorem t298x0 : plane 0 t298x = 0x1451151511151 := by simp only [t298x,plane_cat,List.length_append,t296xl,t297xl,t296x0,t296x1,t296x2,t297x0,t297x1,t297x2] <;> decide
private theorem t298x1 : plane 1 t298x = 0x1114514440444 := by simp only [t298x,plane_cat,List.length_append,t296xl,t297xl,t296x0,t296x1,t296x2,t297x0,t297x1,t297x2] <;> decide
private theorem t298x2 : plane 2 t298x = 0x4000 := by simp only [t298x,plane_cat,List.length_append,t296xl,t297xl,t296x0,t296x1,t296x2,t297x0,t297x1,t297x2] <;> decide
private def t299x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0]
private theorem t299xl : t299x.length = 25 := by decide
private theorem t299x0 : plane 0 t299x = 0x8a88a2 := by decide
private theorem t299x1 : plane 1 t299x = 0x222028 := by decide
private theorem t299x2 : plane 2 t299x = 0x200 := by decide
private def t300x : List ℕ := [4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0]
private theorem t300xl : t300x.length = 24 := by decide
private theorem t300x0 : plane 0 t300x = 0x444544 := by decide
private theorem t300x1 : plane 1 t300x = 0x10110 := by decide
private theorem t300x2 : plane 2 t300x = 0x101001 := by decide
private def t301x : List ℕ := t299x ++ t300x
private theorem t301xl : t301x.length = 49 := by simp only [t301x,plane_cat,List.length_append,t299xl,t300xl,t299x0,t299x1,t299x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x0 : plane 0 t301x = 0x888a888a88a2 := by simp only [t301x,plane_cat,List.length_append,t299xl,t300xl,t299x0,t299x1,t299x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x1 : plane 1 t301x = 0x20220222028 := by simp only [t301x,plane_cat,List.length_append,t299xl,t300xl,t299x0,t299x1,t299x2,t300x0,t300x1,t300x2] <;> decide
private theorem t301x2 : plane 2 t301x = 0x202002000200 := by simp only [t301x,plane_cat,List.length_append,t299xl,t300xl,t299x0,t299x1,t299x2,t300x0,t300x1,t300x2] <;> decide
private def t302x : List ℕ := t298x ++ t301x
private theorem t302xl : t302x.length = 98 := by simp only [t302x,plane_cat,List.length_append,t298xl,t301xl,t298x0,t298x1,t298x2,t301x0,t301x1,t301x2] <;> decide
private theorem t302x0 : plane 0 t302x = 0x1111511151145451151511151 := by simp only [t302x,plane_cat,List.length_append,t298xl,t301xl,t298x0,t298x1,t298x2,t301x0,t301x1,t301x2] <;> decide
private theorem t302x1 : plane 1 t302x = 0x40440444051114514440444 := by simp only [t302x,plane_cat,List.length_append,t298xl,t301xl,t298x0,t298x1,t298x2,t301x0,t301x1,t301x2] <;> decide
private theorem t302x2 : plane 2 t302x = 0x404004000400000000004000 := by simp only [t302x,plane_cat,List.length_append,t298xl,t301xl,t298x0,t298x1,t298x2,t301x0,t301x1,t301x2] <;> decide
private def t303x : List ℕ := t295x ++ t302x
private theorem t303xl : t303x.length = 197 := by simp only [t303x,plane_cat,List.length_append,t295xl,t302xl,t295x0,t295x1,t295x2,t302x0,t302x1,t302x2] <;> decide
private theorem t303x0 : plane 0 t303x = 0x888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22 := by simp only [t303x,plane_cat,List.length_append,t295xl,t302xl,t295x0,t295x1,t295x2,t302x0,t302x1,t302x2] <;> decide
private theorem t303x1 : plane 1 t303x = 0x2022022202888a28a22022208a2228a28880888228a2228a := by simp only [t303x,plane_cat,List.length_append,t295xl,t302xl,t295x0,t295x1,t295x2,t302x0,t302x1,t302x2] <;> decide
private theorem t303x2 : plane 2 t303x = 0x2020020002000000000020002000000000008000800000000 := by simp only [t303x,plane_cat,List.length_append,t295xl,t302xl,t295x0,t295x1,t295x2,t302x0,t302x1,t302x2] <;> decide
private def t304x : List ℕ := [3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]
private theorem t304xl : t304x.length = 25 := by decide
private theorem t304x0 : plane 0 t304x = 0x544545 := by decide
private theorem t304x1 : plane 1 t304x = 0x1110111 := by decide
private theorem t304x2 : plane 2 t304x = 0x1000 := by decide
private def t305x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t305xl : t305x.length = 24 := by decide
private theorem t305x0 : plane 0 t305x = 0x222a22 := by decide
private theorem t305x1 : plane 1 t305x = 0x80880 := by decide
private theorem t305x2 : plane 2 t305x = 0x808008 := by decide
private def t306x : List ℕ := t304x ++ t305x
private theorem t306xl : t306x.length = 49 := by simp only [t306x,plane_cat,List.length_append,t304xl,t305xl,t304x0,t304x1,t304x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x0 : plane 0 t306x = 0x445444544545 := by simp only [t306x,plane_cat,List.length_append,t304xl,t305xl,t304x0,t304x1,t304x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x1 : plane 1 t306x = 0x101101110111 := by simp only [t306x,plane_cat,List.length_append,t304xl,t305xl,t304x0,t304x1,t304x2,t305x0,t305x1,t305x2] <;> decide
private theorem t306x2 : plane 2 t306x = 0x1010010001000 := by simp only [t306x,plane_cat,List.length_append,t304xl,t305xl,t304x0,t304x1,t304x2,t305x0,t305x1,t305x2] <;> decide
private def t307x : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 4, 0, 1, 0, 2, 0, 1, 0]
private theorem t307xl : t307x.length = 24 := by decide
private theorem t307x0 : plane 0 t307x = 0x445454 := by decide
private theorem t307x1 : plane 1 t307x = 0x104511 := by decide
private theorem t307x2 : plane 2 t307x = 0x10000 := by decide
private def t308x : List ℕ := t229x ++ t307x
private theorem t308xl : t308x.length = 49 := by simp only [t308x,plane_cat,List.length_append,t229xl,t307xl,t229x0,t229x1,t229x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x0 : plane 0 t308x = 0x88a8a8a22a2a := by simp only [t308x,plane_cat,List.length_append,t229xl,t307xl,t229x0,t229x1,t229x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x1 : plane 1 t308x = 0x208a2228a288 := by simp only [t308x,plane_cat,List.length_append,t229xl,t307xl,t229x0,t229x1,t229x2,t307x0,t307x1,t307x2] <;> decide
private theorem t308x2 : plane 2 t308x = 0x20000000000 := by simp only [t308x,plane_cat,List.length_append,t229xl,t307xl,t229x0,t229x1,t229x2,t307x0,t307x1,t307x2] <;> decide
private def t309x : List ℕ := t306x ++ t308x
private theorem t309xl : t309x.length = 98 := by simp only [t309x,plane_cat,List.length_append,t306xl,t308xl,t306x0,t306x1,t306x2,t308x0,t308x1,t308x2] <;> decide
private theorem t309x0 : plane 0 t309x = 0x1115151445454445444544545 := by simp only [t309x,plane_cat,List.length_append,t306xl,t308xl,t306x0,t306x1,t306x2,t308x0,t308x1,t308x2] <;> decide
private theorem t309x1 : plane 1 t309x = 0x411444514510101101110111 := by simp only [t309x,plane_cat,List.length_append,t306xl,t308xl,t306x0,t306x1,t306x2,t308x0,t308x1,t308x2] <;> decide
private theorem t309x2 : plane 2 t309x = 0x40000000001010010001000 := by simp only [t309x,plane_cat,List.length_append,t306xl,t308xl,t306x0,t306x1,t306x2,t308x0,t308x1,t308x2] <;> decide
private def t310x : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t310xl : t310x.length = 25 := by decide
private theorem t310x0 : plane 0 t310x = 0x2a208a := by decide
private theorem t310x1 : plane 1 t310x = 0x888228 := by decide
private theorem t310x2 : plane 2 t310x = 0x800 := by decide
private def t311x : List ℕ := [1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0]
private theorem t311xl : t311x.length = 24 := by decide
private theorem t311x0 : plane 0 t311x = 0x151511 := by decide
private theorem t311x1 : plane 1 t311x = 0x514440 := by decide
private theorem t311x2 : plane 2 t311x = 0x4 := by decide
private def t312x : List ℕ := t310x ++ t311x
private theorem t312xl : t312x.length = 49 := by simp only [t312x,plane_cat,List.length_append,t310xl,t311xl,t310x0,t310x1,t310x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x0 : plane 0 t312x = 0x2a2a222a208a := by simp only [t312x,plane_cat,List.length_append,t310xl,t311xl,t310x0,t310x1,t310x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x1 : plane 1 t312x = 0xa28880888228 := by simp only [t312x,plane_cat,List.length_append,t310xl,t311xl,t310x0,t310x1,t310x2,t311x0,t311x1,t311x2] <;> decide
private theorem t312x2 : plane 2 t312x = 0x8000800 := by simp only [t312x,plane_cat,List.length_append,t310xl,t311xl,t310x0,t310x1,t310x2,t311x0,t311x1,t311x2] <;> decide
private def t313x : List ℕ := t280x ++ t312x
private theorem t313xl : t313x.length = 98 := by simp only [t313x,plane_cat,List.length_append,t280xl,t312xl,t280x0,t280x1,t280x2,t312x0,t312x1,t312x2] <;> decide
private theorem t313x0 : plane 0 t313x = 0x545444544115151445454445 := by simp only [t313x,plane_cat,List.length_append,t280xl,t312xl,t280x0,t280x1,t280x2,t312x0,t312x1,t312x2] <;> decide
private theorem t313x1 : plane 1 t313x = 0x1451101110451444514511011 := by simp only [t313x,plane_cat,List.length_append,t280xl,t312xl,t280x0,t280x1,t280x2,t312x0,t312x1,t312x2] <;> decide
private theorem t313x2 : plane 2 t313x = 0x10001000000000000100 := by simp only [t313x,plane_cat,List.length_append,t280xl,t312xl,t280x0,t280x1,t280x2,t312x0,t312x1,t312x2] <;> decide
private def t314x : List ℕ := t309x ++ t313x
private theorem t314xl : t314x.length = 196 := by simp only [t314x,plane_cat,List.length_append,t309xl,t313xl,t309x0,t309x1,t309x2,t313x0,t313x1,t313x2] <;> decide
private theorem t314x0 : plane 0 t314x = 0x1515111510454545115151115115151445454445444544545 := by simp only [t314x,plane_cat,List.length_append,t309xl,t313xl,t309x0,t309x1,t309x2,t313x0,t313x1,t313x2] <;> decide
private theorem t314x1 : plane 1 t314x = 0x5144404441145111451444044411444514510101101110111 := by simp only [t314x,plane_cat,List.length_append,t309xl,t313xl,t309x0,t309x1,t309x2,t313x0,t313x1,t313x2] <;> decide
private theorem t314x2 : plane 2 t314x = 0x40004000000000000400040000000001010010001000 := by simp only [t314x,plane_cat,List.length_append,t309xl,t313xl,t309x0,t309x1,t309x2,t313x0,t313x1,t313x2] <;> decide
private def t315x : List ℕ := t303x ++ t314x
private theorem t315xl : t315x.length = 393 := by simp only [t315x,plane_cat,List.length_append,t303xl,t314xl,t303x0,t303x1,t303x2,t314x0,t314x1,t314x2] <;> decide
private theorem t315x0 : plane 0 t315x = 0x2a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22 := by simp only [t315x,plane_cat,List.length_append,t303xl,t314xl,t303x0,t303x1,t303x2,t314x0,t314x1,t314x2] <;> decide
private theorem t315x1 : plane 1 t315x = 0xa28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a := by simp only [t315x,plane_cat,List.length_append,t303xl,t314xl,t303x0,t303x1,t303x2,t314x0,t314x1,t314x2] <;> decide
private theorem t315x2 : plane 2 t315x = 0x800080000000000008000800000000020200200020002020020002000000000020002000000000008000800000000 := by simp only [t315x,plane_cat,List.length_append,t303xl,t314xl,t303x0,t303x1,t303x2,t314x0,t314x1,t314x2] <;> decide
private def t316x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0]
private theorem t316xl : t316x.length = 25 := by decide
private theorem t316x0 : plane 0 t316x = 0x288a2a := by decide
private theorem t316x1 : plane 1 t316x = 0x8a2888 := by decide
private theorem t316x2 : plane 2 t316x = 0x0 := by decide
private def t317x : List ℕ := t170x ++ t316x
private theorem t317xl : t317x.length = 50 := by simp only [t317x,plane_cat,List.length_append,t170xl,t316xl,t170x0,t170x1,t170x2,t316x0,t316x1,t316x2] <;> decide
private theorem t317x0 : plane 0 t317x = 0x511454545451 := by simp only [t317x,plane_cat,List.length_append,t170xl,t316xl,t170x0,t170x1,t170x2,t316x0,t316x1,t316x2] <;> decide
private theorem t317x1 : plane 1 t317x = 0x1145111451114 := by simp only [t317x,plane_cat,List.length_append,t170xl,t316xl,t170x0,t170x1,t170x2,t316x0,t316x1,t316x2] <;> decide
private theorem t317x2 : plane 2 t317x = 0x0 := by simp only [t317x,plane_cat,List.length_append,t170xl,t316xl,t170x0,t170x1,t170x2,t316x0,t316x1,t316x2] <;> decide
private def t318x : List ℕ := t317x ++ t246x
private theorem t318xl : t318x.length = 99 := by simp only [t318x,plane_cat,List.length_append,t317xl,t246xl,t317x0,t317x1,t317x2,t246x0,t246x1,t246x2] <;> decide
private theorem t318x0 : plane 0 t318x = 0x4544151445454511454545451 := by simp only [t318x,plane_cat,List.length_append,t317xl,t246xl,t317x0,t317x1,t317x2,t246x0,t246x1,t246x2] <;> decide
private theorem t318x1 : plane 1 t318x = 0x1110444514511145111451114 := by simp only [t318x,plane_cat,List.length_append,t317xl,t246xl,t317x0,t317x1,t317x2,t246x0,t246x1,t246x2] <;> decide
private theorem t318x2 : plane 2 t318x = 0x1000000000000000000000 := by simp only [t318x,plane_cat,List.length_append,t317xl,t246xl,t317x0,t317x1,t317x2,t246x0,t246x1,t246x2] <;> decide
private def t319x : List ℕ := t249x ++ t253x
private theorem t319xl : t319x.length = 98 := by simp only [t319x,plane_cat,List.length_append,t249xl,t253xl,t249x0,t249x1,t249x2,t253x0,t253x1,t253x2] <;> decide
private theorem t319x0 : plane 0 t319x = 0x288a8a888a8822a2a288a8a88 := by simp only [t319x,plane_cat,List.length_append,t249xl,t253xl,t249x0,t249x1,t249x2,t253x0,t253x1,t253x2] <;> decide
private theorem t319x1 : plane 1 t319x = 0xa28a22022208a2888a28a220 := by simp only [t319x,plane_cat,List.length_append,t249xl,t253xl,t249x0,t249x1,t249x2,t253x0,t253x1,t253x2] <;> decide
private theorem t319x2 : plane 2 t319x = 0x200020000000000002 := by simp only [t319x,plane_cat,List.length_append,t249xl,t253xl,t249x0,t249x1,t249x2,t253x0,t253x1,t253x2] <;> decide
private def t320x : List ℕ := t318x ++ t319x
private theorem t320xl : t320x.length = 197 := by simp only [t320x,plane_cat,List.length_append,t318xl,t319xl,t318x0,t318x1,t318x2,t319x0,t319x1,t319x2] <;> decide
private theorem t320x0 : plane 0 t320x = 0x14454544454411515144545444544151445454511454545451 := by simp only [t320x,plane_cat,List.length_append,t318xl,t319xl,t318x0,t318x1,t318x2,t319x0,t319x1,t319x2] <;> decide
private theorem t320x1 : plane 1 t320x = 0x5145110111045144451451101110444514511145111451114 := by simp only [t320x,plane_cat,List.length_append,t318xl,t319xl,t318x0,t318x1,t318x2,t319x0,t319x1,t319x2] <;> decide
private theorem t320x2 : plane 2 t320x = 0x1000100000000000010001000000000000000000000 := by simp only [t320x,plane_cat,List.length_append,t318xl,t319xl,t318x0,t318x1,t318x2,t319x0,t319x1,t319x2] <;> decide
private def t321x : List ℕ := [0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2]
private theorem t321xl : t321x.length = 24 := by decide
private theorem t321x0 : plane 0 t321x = 0x222a22 := by decide
private theorem t321x1 : plane 1 t321x = 0x808880 := by decide
private theorem t321x2 : plane 2 t321x = 0x80008 := by decide
private def t322x : List ℕ := t260x ++ t321x
private theorem t322xl : t322x.length = 49 := by simp only [t322x,plane_cat,List.length_append,t260xl,t321xl,t260x0,t260x1,t260x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x0 : plane 0 t322x = 0x445445151445 := by simp only [t322x,plane_cat,List.length_append,t260xl,t321xl,t260x0,t260x1,t260x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x1 : plane 1 t322x = 0x1011101444514 := by simp only [t322x,plane_cat,List.length_append,t260xl,t321xl,t260x0,t260x1,t260x2,t321x0,t321x1,t321x2] <;> decide
private theorem t322x2 : plane 2 t322x = 0x100010000000 := by simp only [t322x,plane_cat,List.length_append,t260xl,t321xl,t260x0,t260x1,t260x2,t321x0,t321x1,t321x2] <;> decide
private def t323x : List ℕ := t256x ++ t322x
private theorem t323xl : t323x.length = 98 := by simp only [t323x,plane_cat,List.length_append,t256xl,t322xl,t256x0,t256x1,t256x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x0 : plane 0 t323x = 0x88a88a2a288a8a888a88a8a8 := by simp only [t323x,plane_cat,List.length_append,t256xl,t322xl,t256x0,t256x1,t256x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x1 : plane 1 t323x = 0x2022202888a28a22022208a22 := by simp only [t323x,plane_cat,List.length_append,t256xl,t322xl,t256x0,t256x1,t256x2,t322x0,t322x1,t322x2] <;> decide
private theorem t323x2 : plane 2 t323x = 0x200020000000000200020000 := by simp only [t323x,plane_cat,List.length_append,t256xl,t322xl,t256x0,t256x1,t256x2,t322x0,t322x1,t322x2] <;> decide
private def t324x : List ℕ := [0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1, 0, 2, 0]
private theorem t324xl : t324x.length = 25 := by decide
private theorem t324x0 : plane 0 t324x = 0x2a222a := by decide
private theorem t324x1 : plane 1 t324x = 0x880808 := by decide
private theorem t324x2 : plane 2 t324x = 0x8080 := by decide
private def t325x : List ℕ := [1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0]
private theorem t325xl : t325x.length = 24 := by decide
private theorem t325x0 : plane 0 t325x = 0x115115 := by decide
private theorem t325x1 : plane 1 t325x = 0x44404 := by decide
private theorem t325x2 : plane 2 t325x = 0x400040 := by decide
private def t326x : List ℕ := t324x ++ t325x
private theorem t326xl : t326x.length = 49 := by simp only [t326x,plane_cat,List.length_append,t324xl,t325xl,t324x0,t324x1,t324x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x0 : plane 0 t326x = 0x22a22a2a222a := by simp only [t326x,plane_cat,List.length_append,t324xl,t325xl,t324x0,t324x1,t324x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x1 : plane 1 t326x = 0x88808880808 := by simp only [t326x,plane_cat,List.length_append,t324xl,t325xl,t324x0,t324x1,t324x2,t325x0,t325x1,t325x2] <;> decide
private theorem t326x2 : plane 2 t326x = 0x800080008080 := by simp only [t326x,plane_cat,List.length_append,t324xl,t325xl,t324x0,t324x1,t324x2,t325x0,t325x1,t325x2] <;> decide
private def t327x : List ℕ := [1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 3, 0, 1]
private theorem t327xl : t327x.length = 25 := by decide
private theorem t327x0 : plane 0 t327x = 0x1511151 := by decide
private theorem t327x1 : plane 1 t327x = 0x404044 := by decide
private theorem t327x2 : plane 2 t327x = 0x40400 := by decide
private def t328x : List ℕ := [0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t328xl : t328x.length = 24 := by decide
private theorem t328x0 : plane 0 t328x = 0x2288a8 := by decide
private theorem t328x1 : plane 1 t328x = 0x8a28a := by decide
private theorem t328x2 : plane 2 t328x = 0x800000 := by decide
private def t329x : List ℕ := t327x ++ t328x
private theorem t329xl : t329x.length = 49 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x0 : plane 0 t329x = 0x451151511151 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x1 : plane 1 t329x = 0x114514404044 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private theorem t329x2 : plane 2 t329x = 0x1000000040400 := by simp only [t329x,plane_cat,List.length_append,t327xl,t328xl,t327x0,t327x1,t327x2,t328x0,t328x1,t328x2] <;> decide
private def t330x : List ℕ := t326x ++ t329x
private theorem t330xl : t330x.length = 98 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x0 : plane 0 t330x = 0x8a22a2a222a222a22a2a222a := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x1 : plane 1 t330x = 0x228a28808088088808880808 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private theorem t330x2 : plane 2 t330x = 0x2000000080800800080008080 := by simp only [t330x,plane_cat,List.length_append,t326xl,t329xl,t326x0,t326x1,t326x2,t329x0,t329x1,t329x2] <;> decide
private def t331x : List ℕ := t323x ++ t330x
private theorem t331xl : t331x.length = 196 := by simp only [t331x,plane_cat,List.length_append,t323xl,t330xl,t323x0,t323x1,t323x2,t330x0,t330x1,t330x2] <;> decide
private theorem t331x0 : plane 0 t331x = 0x2288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8 := by simp only [t331x,plane_cat,List.length_append,t323xl,t330xl,t323x0,t323x1,t323x2,t330x0,t330x1,t330x2] <;> decide
private theorem t331x1 : plane 1 t331x = 0x8a28a2020220222022202022022202888a28a22022208a22 := by simp only [t331x,plane_cat,List.length_append,t323xl,t330xl,t323x0,t323x1,t323x2,t330x0,t330x1,t330x2] <;> decide
private theorem t331x2 : plane 2 t331x = 0x8000000202002000200020200200020000000000200020000 := by simp only [t331x,plane_cat,List.length_append,t323xl,t330xl,t323x0,t323x1,t323x2,t330x0,t330x1,t330x2] <;> decide
private def t332x : List ℕ := t320x ++ t331x
private theorem t332xl : t332x.length = 393 := by simp only [t332x,plane_cat,List.length_append,t320xl,t331xl,t320x0,t320x1,t320x2,t331x0,t331x1,t331x2] <;> decide
private theorem t332x0 : plane 0 t332x = 0x45115151115111511515111511151145451151511151151514454544454411515144545444544151445454511454545451 := by simp only [t332x,plane_cat,List.length_append,t320xl,t331xl,t320x0,t320x1,t320x2,t331x0,t331x1,t331x2] <;> decide
private theorem t332x1 : plane 1 t332x = 0x11451440404404440444040440444051114514440444114445145110111045144451451101110444514511145111451114 := by simp only [t332x,plane_cat,List.length_append,t320xl,t331xl,t320x0,t320x1,t320x2,t331x0,t331x1,t331x2] <;> decide
private theorem t332x2 : plane 2 t332x = 0x100000004040040004000404004000400000000004000400000000001000100000000000010001000000000000000000000 := by simp only [t332x,plane_cat,List.length_append,t320xl,t331xl,t320x0,t320x1,t320x2,t331x0,t331x1,t331x2] <;> decide
private def t333x : List ℕ := t315x ++ t332x
private theorem t333xl : t333x.length = 786 := by simp only [t333x,plane_cat,List.length_append,t315xl,t332xl,t315x0,t315x1,t315x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x0 : plane 0 t333x = 0x8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22 := by simp only [t333x,plane_cat,List.length_append,t315xl,t332xl,t315x0,t315x1,t315x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x1 : plane 1 t333x = 0x228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a := by simp only [t333x,plane_cat,List.length_append,t315xl,t332xl,t315x0,t315x1,t315x2,t332x0,t332x1,t332x2] <;> decide
private theorem t333x2 : plane 2 t333x = 0x20000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000020200200020002020020002000000000020002000000000008000800000000 := by simp only [t333x,plane_cat,List.length_append,t315xl,t332xl,t315x0,t315x1,t315x2,t332x0,t332x1,t332x2] <;> decide
private def t334x : List ℕ := t291x ++ t333x
private theorem t334xl : t334x.length = 1572 := by simp only [t334x,plane_cat,List.length_append,t291xl,t333xl,t291x0,t291x1,t291x2,t333x0,t333x1,t333x2] <;> decide
private theorem t334x0 : plane 0 t334x = 0x2288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [t334x,plane_cat,List.length_append,t291xl,t333xl,t291x0,t291x1,t291x2,t333x0,t333x1,t333x2] <;> decide
private theorem t334x1 : plane 1 t334x = 0x8a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [t334x,plane_cat,List.length_append,t291xl,t333xl,t291x0,t291x1,t291x2,t333x0,t333x1,t333x2] <;> decide
private theorem t334x2 : plane 2 t334x = 0x800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [t334x,plane_cat,List.length_append,t291xl,t333xl,t291x0,t291x1,t291x2,t333x0,t333x1,t333x2] <;> decide
private def t335x : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 2]
private theorem t335xl : t335x.length = 10 := by decide
private theorem t335x0 : plane 0 t335x = 0xa2 := by decide
private theorem t335x1 : plane 1 t335x = 0x228 := by decide
private theorem t335x2 : plane 2 t335x = 0x0 := by decide
private def t336x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4]
private theorem t336xl : t336x.length = 16 := by decide
private theorem t336x0 : plane 0 t336x = 0x22a2 := by decide
private theorem t336x1 : plane 1 t336x = 0x888 := by decide
private theorem t336x2 : plane 2 t336x = 0x8000 := by decide
private def t337x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private theorem t337xl : t337x.length = 16 := by decide
private theorem t337x0 : plane 0 t337x = 0xa2a2 := by decide
private theorem t337x1 : plane 1 t337x = 0x888 := by decide
private theorem t337x2 : plane 2 t337x = 0x8000 := by decide
private def t338x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 5]
private theorem t338xl : t338x.length = 32 := by decide
private theorem t338x0 : plane 0 t338x = 0xa2a222a2 := by decide
private theorem t338x1 : plane 1 t338x = 0x8880888 := by decide
private theorem t338x2 : plane 2 t338x = 0x80008000 := by decide
private def t339x : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 4, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0, 6]
private theorem t339xl : t339x.length = 32 := by decide
private theorem t339x0 : plane 0 t339x = 0x22a222a2 := by decide
private theorem t339x1 : plane 1 t339x = 0x88880888 := by decide
private theorem t339x2 : plane 2 t339x = 0x80008000 := by decide
private def t340x : List ℕ := [0, 1, 0, 2, 0, 1]
private theorem t340xl : t340x.length = 6 := by decide
private theorem t340x0 : plane 0 t340x = 0x22 := by decide
private theorem t340x1 : plane 1 t340x = 0x8 := by decide
private theorem t340x2 : plane 2 t340x = 0x0 := by decide
private def g10 := t334x ++ t336x
private theorem g10l : g10.length = 1588 := by simp only [g10,plane_cat,List.length_append,t334xl,t336xl,t334x0,t334x1,t334x2,t336x0,t336x1,t336x2] <;> decide
private theorem g100 : plane 0 g10 = 0x22a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g10,plane_cat,List.length_append,t334xl,t336xl,t334x0,t334x1,t334x2,t336x0,t336x1,t336x2] <;> decide
private theorem g101 : plane 1 g10 = 0x88808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g10,plane_cat,List.length_append,t334xl,t336xl,t334x0,t334x1,t334x2,t336x0,t336x1,t336x2] <;> decide
private theorem g102 : plane 2 g10 = 0x8000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g10,plane_cat,List.length_append,t334xl,t336xl,t334x0,t334x1,t334x2,t336x0,t336x1,t336x2] <;> decide
private def g11 := g10 ++ t335x
private theorem g11l : g11.length = 1598 := by simp only [g11,plane_cat,List.length_append,g10l,t335xl,g100,g101,g102,t335x0,t335x1,t335x2] <;> decide
private theorem g110 : plane 0 g11 = 0xa222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g11,plane_cat,List.length_append,g10l,t335xl,g100,g101,g102,t335x0,t335x1,t335x2] <;> decide
private theorem g111 : plane 1 g11 = 0x228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g11,plane_cat,List.length_append,g10l,t335xl,g100,g101,g102,t335x0,t335x1,t335x2] <;> decide
private theorem g112 : plane 2 g11 = 0x8000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g11,plane_cat,List.length_append,g10l,t335xl,g100,g101,g102,t335x0,t335x1,t335x2] <;> decide
private def g12 := t334x ++ t337x
private theorem g12l : g12.length = 1588 := by simp only [g12,plane_cat,List.length_append,t334xl,t337xl,t334x0,t334x1,t334x2,t337x0,t337x1,t337x2] <;> decide
private theorem g120 : plane 0 g12 = 0xa2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g12,plane_cat,List.length_append,t334xl,t337xl,t334x0,t334x1,t334x2,t337x0,t337x1,t337x2] <;> decide
private theorem g121 : plane 1 g12 = 0x88808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g12,plane_cat,List.length_append,t334xl,t337xl,t334x0,t334x1,t334x2,t337x0,t337x1,t337x2] <;> decide
private theorem g122 : plane 2 g12 = 0x8000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g12,plane_cat,List.length_append,t334xl,t337xl,t334x0,t334x1,t334x2,t337x0,t337x1,t337x2] <;> decide
private def g13 := g11 ++ g12
private theorem g13l : g13.length = 3186 := by simp only [g13,plane_cat,List.length_append,g11l,g12l,g110,g111,g112,g120,g121,g122] <;> decide
private theorem g130 : plane 0 g13 = 0x28a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g13,plane_cat,List.length_append,g11l,g12l,g110,g111,g112,g120,g121,g122] <;> decide
private theorem g131 : plane 1 g13 = 0x2220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g13,plane_cat,List.length_append,g11l,g12l,g110,g111,g112,g120,g121,g122] <;> decide
private theorem g132 : plane 2 g13 = 0x20002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g13,plane_cat,List.length_append,g11l,g12l,g110,g111,g112,g120,g121,g122] <;> decide
private def g14 := g13 ++ t338x
private theorem g14l : g14.length = 3218 := by simp only [g14,plane_cat,List.length_append,g13l,t338xl,g130,g131,g132,t338x0,t338x1,t338x2] <;> decide
private theorem g140 : plane 0 g14 = 0x28a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g14,plane_cat,List.length_append,g13l,t338xl,g130,g131,g132,t338x0,t338x1,t338x2] <;> decide
private theorem g141 : plane 1 g14 = 0x222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g14,plane_cat,List.length_append,g13l,t338xl,g130,g131,g132,t338x0,t338x1,t338x2] <;> decide
private theorem g142 : plane 2 g14 = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g14,plane_cat,List.length_append,g13l,t338xl,g130,g131,g132,t338x0,t338x1,t338x2] <;> decide
private def g15 := g14 ++ t335x
private theorem g15l : g15.length = 3228 := by simp only [g15,plane_cat,List.length_append,g14l,t335xl,g140,g141,g142,t335x0,t335x1,t335x2] <;> decide
private theorem g150 : plane 0 g15 = 0x28a8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g15,plane_cat,List.length_append,g14l,t335xl,g140,g141,g142,t335x0,t335x1,t335x2] <;> decide
private theorem g151 : plane 1 g15 = 0x8a0222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g15,plane_cat,List.length_append,g14l,t335xl,g140,g141,g142,t335x0,t335x1,t335x2] <;> decide
private theorem g152 : plane 2 g15 = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g15,plane_cat,List.length_append,g14l,t335xl,g140,g141,g142,t335x0,t335x1,t335x2] <;> decide
private def g16 := g13 ++ t339x
private theorem g16l : g16.length = 3218 := by simp only [g16,plane_cat,List.length_append,g13l,t339xl,g130,g131,g132,t339x0,t339x1,t339x2] <;> decide
private theorem g160 : plane 0 g16 = 0x8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g16,plane_cat,List.length_append,g13l,t339xl,g130,g131,g132,t339x0,t339x1,t339x2] <;> decide
private theorem g161 : plane 1 g16 = 0x2222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g16,plane_cat,List.length_append,g13l,t339xl,g130,g131,g132,t339x0,t339x1,t339x2] <;> decide
private theorem g162 : plane 2 g16 = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g16,plane_cat,List.length_append,g13l,t339xl,g130,g131,g132,t339x0,t339x1,t339x2] <;> decide
private def g17 := g15 ++ g16
private theorem g17l : g17.length = 6446 := by simp only [g17,plane_cat,List.length_append,g15l,g16l,g150,g151,g152,g160,g161,g162] <;> decide
private theorem g170 : plane 0 g17 = 0x8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a28a8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g17,plane_cat,List.length_append,g15l,g16l,g150,g151,g152,g160,g161,g162] <;> decide
private theorem g171 : plane 1 g17 = 0x2222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a0222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g17,plane_cat,List.length_append,g15l,g16l,g150,g151,g152,g160,g161,g162] <;> decide
private theorem g172 : plane 2 g17 = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g17,plane_cat,List.length_append,g15l,g16l,g150,g151,g152,g160,g161,g162] <;> decide
private def g18 := g17 ++ t340x
private theorem g18l : g18.length = 6452 := by simp only [g18,plane_cat,List.length_append,g17l,t340xl,g170,g171,g172,t340x0,t340x1,t340x2] <;> decide
private theorem g180 : plane 0 g18 = 0x888a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a28a8a888a8a8a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a222a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a := by simp only [g18,plane_cat,List.length_append,g17l,t340xl,g170,g171,g172,t340x0,t340x1,t340x2] <;> decide
private theorem g181 : plane 1 g18 = 0x22222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a0222022202220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2228088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a288 := by simp only [g18,plane_cat,List.length_append,g17l,t340xl,g170,g171,g172,t340x0,t340x1,t340x2] <;> decide
private theorem g182 : plane 2 g18 = 0x2000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200020002000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000002020020002000202002000200000000002000200000000000800080000000000008000800000000000000000000000002000200000000000020002000000000000080800800080008080080008000000000080008000000000020002000000000000200020000000000000000000000000080008000000000000800080000000000008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000 := by simp only [g18,plane_cat,List.length_append,g17l,t340xl,g170,g171,g172,t340x0,t340x1,t340x2] <;> decide
private def target := g2 ++ g18
private def test (p : ℕ) := check37 0x2222a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a8a2a2a222a2a2a22288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a8a8a22a2a2888a888a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a888a888a88a8a888a888a88a2a288a8a888a88a8a8a22a2a222a208a8a8a22a2a222a20a8a22a2a288a2a2a2a288a8a888a8822a2a288a8a888a88a88a8a8a22a2a222a222a22a2a222a222a228a8a22a2a222a22a2a288a8a888a8822a2a288a8a888a882a288a8a8a228a8a8a8a22a2a222a208a8a8a22a2a222a22a2a288a8a944545451151514894454511288a8b444a22a2c4a22522225115168894454511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a288944545451151514894454511288a8b444a22a2c4a225222251151688944545112889515288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511515144545452251151444a22a2d11288a8b128894888944545a22511514511288a8a8a22a2a291288a8a225115168894454589444a4444a22a2d11288a8a22511288a8a8a22a2a511515144545452251151444a22a2d11288a8b128894888944545a2251151444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a28a22511515144545452251151444a22a2d11288a8b128894888944545a2251151444a225454a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a288944545451151514894454511288a8b444a22a2c4a2252222511516889445451444a22a2a288a8a8a44a22a288944545a22511516251129111288a8b444a22a2889444a2 0x888880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a222808880888088808a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a28880888228a2888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a2228a2888a02220228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a2020220222022202022022202888a28a22022208a2228a28880888228a2228a2888088822228a2888a2888a2888a28a22022208a2888a28a22022208a28a2228a28808088088808880808808880a2228a2888088822888a28a22022208a2888a28a2202220888a28a2228a2228a2228a28880888228a2228a2888088822888a28a22294511145144452229111a44522222911488891148889488a444452229111a44528a2228a2888a4452223488a4444522291112229111291148888a44522234522294511145144452229111a44522222911488891148889488a444452229111a445224444528a2228a2888a4452223488a4444522291112229111291148888a4452223488a514445145111488a444691148888a44522224452222522291111488a44468a44528a2228a2888a4452223488a4444522291112229111291148888a4452223488a44a28a2228a2888a514445145111488a444691148888a44522224452222522291111488a44469114a2888a28a2229114888d22291111488a444488a4444a445222229114888d1488a514445145111488a444691148888a44522224452222522291111488a444691148911114a2888a28a2229114888d22291111488a444488a4444a445222229114888d22294511145144452229111a44522222911488891148889488a444452229111a29114a2888a28a2229114888d22291111488a444488a4444a445222229114888d2229128 0x800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000800080008000800000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000808008000800080800800080000000000800080000000000200020000000000002000200000000000000000000000000800080000000000008000800000000000020200200020002020020002000000000020002000000000008000800000000000080008000000000000000000000000020002000000000000200020000000000002000200000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000202002000200020200200020000000000200020000000000080008000000000000800080000000000000000000000000200020000000000002000200000000000008080080008000808008000800000000008000800000000002000200000000000020002000000000000000000000000008000800000000000080008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9678 p
private theorem pass0 : (List.range 64).all (fun i => test (1+i)) := by decide
private theorem pass64 : (List.range 64).all (fun i => test (65+i)) := by decide
private theorem pass128 : (List.range 64).all (fun i => test (129+i)) := by decide
private theorem pass192 : (List.range 64).all (fun i => test (193+i)) := by decide
private theorem pass256 : (List.range 64).all (fun i => test (257+i)) := by decide
private theorem pass320 : (List.range 64).all (fun i => test (321+i)) := by decide
private theorem pass384 : (List.range 64).all (fun i => test (385+i)) := by decide
private theorem pass448 : (List.range 64).all (fun i => test (449+i)) := by decide
private theorem pass512 : (List.range 64).all (fun i => test (513+i)) := by decide
private theorem pass576 : (List.range 64).all (fun i => test (577+i)) := by decide
private theorem pass640 : (List.range 64).all (fun i => test (641+i)) := by decide
private theorem pass704 : (List.range 64).all (fun i => test (705+i)) := by decide
private theorem pass768 : (List.range 64).all (fun i => test (769+i)) := by decide
private theorem pass832 : (List.range 64).all (fun i => test (833+i)) := by decide
private theorem pass896 : (List.range 64).all (fun i => test (897+i)) := by decide
private theorem pass960 : (List.range 64).all (fun i => test (961+i)) := by decide
private theorem pass1024 : (List.range 64).all (fun i => test (1025+i)) := by decide
private theorem pass1088 : (List.range 64).all (fun i => test (1089+i)) := by decide
private theorem pass1152 : (List.range 64).all (fun i => test (1153+i)) := by decide
private theorem pass1216 : (List.range 64).all (fun i => test (1217+i)) := by decide
private theorem pass1280 : (List.range 64).all (fun i => test (1281+i)) := by decide
private theorem pass1344 : (List.range 64).all (fun i => test (1345+i)) := by decide
private theorem pass1408 : (List.range 64).all (fun i => test (1409+i)) := by decide
private theorem pass1472 : (List.range 64).all (fun i => test (1473+i)) := by decide
private theorem pass1536 : (List.range 64).all (fun i => test (1537+i)) := by decide
private theorem pass1600 : (List.range 64).all (fun i => test (1601+i)) := by decide
private theorem pass1664 : (List.range 64).all (fun i => test (1665+i)) := by decide
private theorem pass1728 : (List.range 64).all (fun i => test (1729+i)) := by decide
private theorem pass1792 : (List.range 64).all (fun i => test (1793+i)) := by decide
private theorem pass1856 : (List.range 64).all (fun i => test (1857+i)) := by decide
private theorem pass1920 : (List.range 64).all (fun i => test (1921+i)) := by decide
private theorem pass1984 : (List.range 64).all (fun i => test (1985+i)) := by decide
private theorem pass2048 : (List.range 64).all (fun i => test (2049+i)) := by decide
private theorem pass2112 : (List.range 64).all (fun i => test (2113+i)) := by decide
private theorem pass2176 : (List.range 64).all (fun i => test (2177+i)) := by decide
private theorem pass2240 : (List.range 64).all (fun i => test (2241+i)) := by decide
private theorem pass2304 : (List.range 64).all (fun i => test (2305+i)) := by decide
private theorem pass2368 : (List.range 64).all (fun i => test (2369+i)) := by decide
private theorem pass2432 : (List.range 64).all (fun i => test (2433+i)) := by decide
private theorem pass2496 : (List.range 64).all (fun i => test (2497+i)) := by decide
private theorem pass2560 : (List.range 64).all (fun i => test (2561+i)) := by decide
private theorem pass2624 : (List.range 64).all (fun i => test (2625+i)) := by decide
private theorem pass2688 : (List.range 64).all (fun i => test (2689+i)) := by decide
private theorem pass2752 : (List.range 64).all (fun i => test (2753+i)) := by decide
private theorem pass2816 : (List.range 64).all (fun i => test (2817+i)) := by decide
private theorem pass2880 : (List.range 64).all (fun i => test (2881+i)) := by decide
private theorem pass2944 : (List.range 64).all (fun i => test (2945+i)) := by decide
private theorem pass3008 : (List.range 64).all (fun i => test (3009+i)) := by decide
private theorem pass3072 : (List.range 64).all (fun i => test (3073+i)) := by decide
private theorem pass3136 : (List.range 64).all (fun i => test (3137+i)) := by decide
private theorem pass3200 : (List.range 64).all (fun i => test (3201+i)) := by decide
private theorem pass3264 : (List.range 64).all (fun i => test (3265+i)) := by decide
private theorem pass3328 : (List.range 64).all (fun i => test (3329+i)) := by decide
private theorem pass3392 : (List.range 64).all (fun i => test (3393+i)) := by decide
private theorem pass3456 : (List.range 64).all (fun i => test (3457+i)) := by decide
private theorem pass3520 : (List.range 64).all (fun i => test (3521+i)) := by decide
private theorem pass3584 : (List.range 64).all (fun i => test (3585+i)) := by decide
private theorem pass3648 : (List.range 64).all (fun i => test (3649+i)) := by decide
private theorem pass3712 : (List.range 64).all (fun i => test (3713+i)) := by decide
private theorem pass3776 : (List.range 64).all (fun i => test (3777+i)) := by decide
private theorem pass3840 : (List.range 64).all (fun i => test (3841+i)) := by decide
private theorem pass3904 : (List.range 64).all (fun i => test (3905+i)) := by decide
private theorem pass3968 : (List.range 64).all (fun i => test (3969+i)) := by decide
private theorem pass4032 : (List.range 64).all (fun i => test (4033+i)) := by decide
private theorem pass4096 : (List.range 64).all (fun i => test (4097+i)) := by decide
private theorem pass4160 : (List.range 64).all (fun i => test (4161+i)) := by decide
private theorem pass4224 : (List.range 64).all (fun i => test (4225+i)) := by decide
private theorem pass4288 : (List.range 64).all (fun i => test (4289+i)) := by decide
private theorem pass4352 : (List.range 64).all (fun i => test (4353+i)) := by decide
private theorem pass4416 : (List.range 64).all (fun i => test (4417+i)) := by decide
private theorem pass4480 : (List.range 64).all (fun i => test (4481+i)) := by decide
private theorem pass4544 : (List.range 64).all (fun i => test (4545+i)) := by decide
private theorem pass4608 : (List.range 64).all (fun i => test (4609+i)) := by decide
private theorem pass4672 : (List.range 64).all (fun i => test (4673+i)) := by decide
private theorem pass4736 : (List.range 64).all (fun i => test (4737+i)) := by decide
private theorem pass4800 : (List.range 39).all (fun i => test (4801+i)) := by decide
private theorem cert : ∀ (a p : ℕ), 0<p → a+2*p ≤ target.length → (∀ i, a ≤ i → i < a+p → target[i]? = target[i+p]?) → False := by
 apply finite_sound;intro p hp hb
 simp only [target,plane_cat,List.length_append,g2l,g18l,g20,g180,g21,g181,g22,g182] at *
 change test p
 by_cases h0 : p ≤ 64
 · simpa only [show 1+(p-1)=p by omega] using List.all_eq_true.mp pass0 (p-1) (List.mem_range.mpr (by omega))
 by_cases h64 : p ≤ 128
 · simpa only [show 65+(p-65)=p by omega] using List.all_eq_true.mp pass64 (p-65) (List.mem_range.mpr (by omega))
 by_cases h128 : p ≤ 192
 · simpa only [show 129+(p-129)=p by omega] using List.all_eq_true.mp pass128 (p-129) (List.mem_range.mpr (by omega))
 by_cases h192 : p ≤ 256
 · simpa only [show 193+(p-193)=p by omega] using List.all_eq_true.mp pass192 (p-193) (List.mem_range.mpr (by omega))
 by_cases h256 : p ≤ 320
 · simpa only [show 257+(p-257)=p by omega] using List.all_eq_true.mp pass256 (p-257) (List.mem_range.mpr (by omega))
 by_cases h320 : p ≤ 384
 · simpa only [show 321+(p-321)=p by omega] using List.all_eq_true.mp pass320 (p-321) (List.mem_range.mpr (by omega))
 by_cases h384 : p ≤ 448
 · simpa only [show 385+(p-385)=p by omega] using List.all_eq_true.mp pass384 (p-385) (List.mem_range.mpr (by omega))
 by_cases h448 : p ≤ 512
 · simpa only [show 449+(p-449)=p by omega] using List.all_eq_true.mp pass448 (p-449) (List.mem_range.mpr (by omega))
 by_cases h512 : p ≤ 576
 · simpa only [show 513+(p-513)=p by omega] using List.all_eq_true.mp pass512 (p-513) (List.mem_range.mpr (by omega))
 by_cases h576 : p ≤ 640
 · simpa only [show 577+(p-577)=p by omega] using List.all_eq_true.mp pass576 (p-577) (List.mem_range.mpr (by omega))
 by_cases h640 : p ≤ 704
 · simpa only [show 641+(p-641)=p by omega] using List.all_eq_true.mp pass640 (p-641) (List.mem_range.mpr (by omega))
 by_cases h704 : p ≤ 768
 · simpa only [show 705+(p-705)=p by omega] using List.all_eq_true.mp pass704 (p-705) (List.mem_range.mpr (by omega))
 by_cases h768 : p ≤ 832
 · simpa only [show 769+(p-769)=p by omega] using List.all_eq_true.mp pass768 (p-769) (List.mem_range.mpr (by omega))
 by_cases h832 : p ≤ 896
 · simpa only [show 833+(p-833)=p by omega] using List.all_eq_true.mp pass832 (p-833) (List.mem_range.mpr (by omega))
 by_cases h896 : p ≤ 960
 · simpa only [show 897+(p-897)=p by omega] using List.all_eq_true.mp pass896 (p-897) (List.mem_range.mpr (by omega))
 by_cases h960 : p ≤ 1024
 · simpa only [show 961+(p-961)=p by omega] using List.all_eq_true.mp pass960 (p-961) (List.mem_range.mpr (by omega))
 by_cases h1024 : p ≤ 1088
 · simpa only [show 1025+(p-1025)=p by omega] using List.all_eq_true.mp pass1024 (p-1025) (List.mem_range.mpr (by omega))
 by_cases h1088 : p ≤ 1152
 · simpa only [show 1089+(p-1089)=p by omega] using List.all_eq_true.mp pass1088 (p-1089) (List.mem_range.mpr (by omega))
 by_cases h1152 : p ≤ 1216
 · simpa only [show 1153+(p-1153)=p by omega] using List.all_eq_true.mp pass1152 (p-1153) (List.mem_range.mpr (by omega))
 by_cases h1216 : p ≤ 1280
 · simpa only [show 1217+(p-1217)=p by omega] using List.all_eq_true.mp pass1216 (p-1217) (List.mem_range.mpr (by omega))
 by_cases h1280 : p ≤ 1344
 · simpa only [show 1281+(p-1281)=p by omega] using List.all_eq_true.mp pass1280 (p-1281) (List.mem_range.mpr (by omega))
 by_cases h1344 : p ≤ 1408
 · simpa only [show 1345+(p-1345)=p by omega] using List.all_eq_true.mp pass1344 (p-1345) (List.mem_range.mpr (by omega))
 by_cases h1408 : p ≤ 1472
 · simpa only [show 1409+(p-1409)=p by omega] using List.all_eq_true.mp pass1408 (p-1409) (List.mem_range.mpr (by omega))
 by_cases h1472 : p ≤ 1536
 · simpa only [show 1473+(p-1473)=p by omega] using List.all_eq_true.mp pass1472 (p-1473) (List.mem_range.mpr (by omega))
 by_cases h1536 : p ≤ 1600
 · simpa only [show 1537+(p-1537)=p by omega] using List.all_eq_true.mp pass1536 (p-1537) (List.mem_range.mpr (by omega))
 by_cases h1600 : p ≤ 1664
 · simpa only [show 1601+(p-1601)=p by omega] using List.all_eq_true.mp pass1600 (p-1601) (List.mem_range.mpr (by omega))
 by_cases h1664 : p ≤ 1728
 · simpa only [show 1665+(p-1665)=p by omega] using List.all_eq_true.mp pass1664 (p-1665) (List.mem_range.mpr (by omega))
 by_cases h1728 : p ≤ 1792
 · simpa only [show 1729+(p-1729)=p by omega] using List.all_eq_true.mp pass1728 (p-1729) (List.mem_range.mpr (by omega))
 by_cases h1792 : p ≤ 1856
 · simpa only [show 1793+(p-1793)=p by omega] using List.all_eq_true.mp pass1792 (p-1793) (List.mem_range.mpr (by omega))
 by_cases h1856 : p ≤ 1920
 · simpa only [show 1857+(p-1857)=p by omega] using List.all_eq_true.mp pass1856 (p-1857) (List.mem_range.mpr (by omega))
 by_cases h1920 : p ≤ 1984
 · simpa only [show 1921+(p-1921)=p by omega] using List.all_eq_true.mp pass1920 (p-1921) (List.mem_range.mpr (by omega))
 by_cases h1984 : p ≤ 2048
 · simpa only [show 1985+(p-1985)=p by omega] using List.all_eq_true.mp pass1984 (p-1985) (List.mem_range.mpr (by omega))
 by_cases h2048 : p ≤ 2112
 · simpa only [show 2049+(p-2049)=p by omega] using List.all_eq_true.mp pass2048 (p-2049) (List.mem_range.mpr (by omega))
 by_cases h2112 : p ≤ 2176
 · simpa only [show 2113+(p-2113)=p by omega] using List.all_eq_true.mp pass2112 (p-2113) (List.mem_range.mpr (by omega))
 by_cases h2176 : p ≤ 2240
 · simpa only [show 2177+(p-2177)=p by omega] using List.all_eq_true.mp pass2176 (p-2177) (List.mem_range.mpr (by omega))
 by_cases h2240 : p ≤ 2304
 · simpa only [show 2241+(p-2241)=p by omega] using List.all_eq_true.mp pass2240 (p-2241) (List.mem_range.mpr (by omega))
 by_cases h2304 : p ≤ 2368
 · simpa only [show 2305+(p-2305)=p by omega] using List.all_eq_true.mp pass2304 (p-2305) (List.mem_range.mpr (by omega))
 by_cases h2368 : p ≤ 2432
 · simpa only [show 2369+(p-2369)=p by omega] using List.all_eq_true.mp pass2368 (p-2369) (List.mem_range.mpr (by omega))
 by_cases h2432 : p ≤ 2496
 · simpa only [show 2433+(p-2433)=p by omega] using List.all_eq_true.mp pass2432 (p-2433) (List.mem_range.mpr (by omega))
 by_cases h2496 : p ≤ 2560
 · simpa only [show 2497+(p-2497)=p by omega] using List.all_eq_true.mp pass2496 (p-2497) (List.mem_range.mpr (by omega))
 by_cases h2560 : p ≤ 2624
 · simpa only [show 2561+(p-2561)=p by omega] using List.all_eq_true.mp pass2560 (p-2561) (List.mem_range.mpr (by omega))
 by_cases h2624 : p ≤ 2688
 · simpa only [show 2625+(p-2625)=p by omega] using List.all_eq_true.mp pass2624 (p-2625) (List.mem_range.mpr (by omega))
 by_cases h2688 : p ≤ 2752
 · simpa only [show 2689+(p-2689)=p by omega] using List.all_eq_true.mp pass2688 (p-2689) (List.mem_range.mpr (by omega))
 by_cases h2752 : p ≤ 2816
 · simpa only [show 2753+(p-2753)=p by omega] using List.all_eq_true.mp pass2752 (p-2753) (List.mem_range.mpr (by omega))
 by_cases h2816 : p ≤ 2880
 · simpa only [show 2817+(p-2817)=p by omega] using List.all_eq_true.mp pass2816 (p-2817) (List.mem_range.mpr (by omega))
 by_cases h2880 : p ≤ 2944
 · simpa only [show 2881+(p-2881)=p by omega] using List.all_eq_true.mp pass2880 (p-2881) (List.mem_range.mpr (by omega))
 by_cases h2944 : p ≤ 3008
 · simpa only [show 2945+(p-2945)=p by omega] using List.all_eq_true.mp pass2944 (p-2945) (List.mem_range.mpr (by omega))
 by_cases h3008 : p ≤ 3072
 · simpa only [show 3009+(p-3009)=p by omega] using List.all_eq_true.mp pass3008 (p-3009) (List.mem_range.mpr (by omega))
 by_cases h3072 : p ≤ 3136
 · simpa only [show 3073+(p-3073)=p by omega] using List.all_eq_true.mp pass3072 (p-3073) (List.mem_range.mpr (by omega))
 by_cases h3136 : p ≤ 3200
 · simpa only [show 3137+(p-3137)=p by omega] using List.all_eq_true.mp pass3136 (p-3137) (List.mem_range.mpr (by omega))
 by_cases h3200 : p ≤ 3264
 · simpa only [show 3201+(p-3201)=p by omega] using List.all_eq_true.mp pass3200 (p-3201) (List.mem_range.mpr (by omega))
 by_cases h3264 : p ≤ 3328
 · simpa only [show 3265+(p-3265)=p by omega] using List.all_eq_true.mp pass3264 (p-3265) (List.mem_range.mpr (by omega))
 by_cases h3328 : p ≤ 3392
 · simpa only [show 3329+(p-3329)=p by omega] using List.all_eq_true.mp pass3328 (p-3329) (List.mem_range.mpr (by omega))
 by_cases h3392 : p ≤ 3456
 · simpa only [show 3393+(p-3393)=p by omega] using List.all_eq_true.mp pass3392 (p-3393) (List.mem_range.mpr (by omega))
 by_cases h3456 : p ≤ 3520
 · simpa only [show 3457+(p-3457)=p by omega] using List.all_eq_true.mp pass3456 (p-3457) (List.mem_range.mpr (by omega))
 by_cases h3520 : p ≤ 3584
 · simpa only [show 3521+(p-3521)=p by omega] using List.all_eq_true.mp pass3520 (p-3521) (List.mem_range.mpr (by omega))
 by_cases h3584 : p ≤ 3648
 · simpa only [show 3585+(p-3585)=p by omega] using List.all_eq_true.mp pass3584 (p-3585) (List.mem_range.mpr (by omega))
 by_cases h3648 : p ≤ 3712
 · simpa only [show 3649+(p-3649)=p by omega] using List.all_eq_true.mp pass3648 (p-3649) (List.mem_range.mpr (by omega))
 by_cases h3712 : p ≤ 3776
 · simpa only [show 3713+(p-3713)=p by omega] using List.all_eq_true.mp pass3712 (p-3713) (List.mem_range.mpr (by omega))
 by_cases h3776 : p ≤ 3840
 · simpa only [show 3777+(p-3777)=p by omega] using List.all_eq_true.mp pass3776 (p-3777) (List.mem_range.mpr (by omega))
 by_cases h3840 : p ≤ 3904
 · simpa only [show 3841+(p-3841)=p by omega] using List.all_eq_true.mp pass3840 (p-3841) (List.mem_range.mpr (by omega))
 by_cases h3904 : p ≤ 3968
 · simpa only [show 3905+(p-3905)=p by omega] using List.all_eq_true.mp pass3904 (p-3905) (List.mem_range.mpr (by omega))
 by_cases h3968 : p ≤ 4032
 · simpa only [show 3969+(p-3969)=p by omega] using List.all_eq_true.mp pass3968 (p-3969) (List.mem_range.mpr (by omega))
 by_cases h4032 : p ≤ 4096
 · simpa only [show 4033+(p-4033)=p by omega] using List.all_eq_true.mp pass4032 (p-4033) (List.mem_range.mpr (by omega))
 by_cases h4096 : p ≤ 4160
 · simpa only [show 4097+(p-4097)=p by omega] using List.all_eq_true.mp pass4096 (p-4097) (List.mem_range.mpr (by omega))
 by_cases h4160 : p ≤ 4224
 · simpa only [show 4161+(p-4161)=p by omega] using List.all_eq_true.mp pass4160 (p-4161) (List.mem_range.mpr (by omega))
 by_cases h4224 : p ≤ 4288
 · simpa only [show 4225+(p-4225)=p by omega] using List.all_eq_true.mp pass4224 (p-4225) (List.mem_range.mpr (by omega))
 by_cases h4288 : p ≤ 4352
 · simpa only [show 4289+(p-4289)=p by omega] using List.all_eq_true.mp pass4288 (p-4289) (List.mem_range.mpr (by omega))
 by_cases h4352 : p ≤ 4416
 · simpa only [show 4353+(p-4353)=p by omega] using List.all_eq_true.mp pass4352 (p-4353) (List.mem_range.mpr (by omega))
 by_cases h4416 : p ≤ 4480
 · simpa only [show 4417+(p-4417)=p by omega] using List.all_eq_true.mp pass4416 (p-4417) (List.mem_range.mpr (by omega))
 by_cases h4480 : p ≤ 4544
 · simpa only [show 4481+(p-4481)=p by omega] using List.all_eq_true.mp pass4480 (p-4481) (List.mem_range.mpr (by omega))
 by_cases h4544 : p ≤ 4608
 · simpa only [show 4545+(p-4545)=p by omega] using List.all_eq_true.mp pass4544 (p-4545) (List.mem_range.mpr (by omega))
 by_cases h4608 : p ≤ 4672
 · simpa only [show 4609+(p-4609)=p by omega] using List.all_eq_true.mp pass4608 (p-4609) (List.mem_range.mpr (by omega))
 by_cases h4672 : p ≤ 4736
 · simpa only [show 4673+(p-4673)=p by omega] using List.all_eq_true.mp pass4672 (p-4673) (List.mem_range.mpr (by omega))
 by_cases h4736 : p ≤ 4800
 · simpa only [show 4737+(p-4737)=p by omega] using List.all_eq_true.mp pass4736 (p-4737) (List.mem_range.mpr (by omega))
 by_cases h4800 : p ≤ 4839
 · simpa only [show 4801+(p-4801)=p by omega] using List.all_eq_true.mp pass4800 (p-4801) (List.mem_range.mpr (by omega))
 omega
#print axioms cert
private def Q := t227x
private def Z := Q++[1,2]
private def D : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]
private def B := D++[1,2,0,1,0,3]
private theorem shape39 : Z ++ (big B 2).take ((big B 1).length+6) = target := by
 rw [prefix_two39,lift_succ39,lift_zero39]
 have ep : pairs B = t334x := by rfl
 rw [ep]
 rfl
#print axioms shape39
private theorem concreteLeft39 (raised : ∀ n, NoSq (center ++ liftLast (big B n))) (n : ℕ) : NoSq (Z ++ big B (2+n)) := by
 have bnd : ∀ x ∈ B, x ≤ 3 := by
   have e : B.all (· ≤ 3) := by decide
   exact fun x hx => of_decide_eq_true (List.all_eq_true.mp e x hx)
 have l0 : (big B 0).length=3186 := by decide
 have l1 : (big B 1).length=6446 := by rw [big_step B 0];simp only [List.length_append,lift_len38,l0];decide
 have l2 : (big B 2).length=13030 := by rw [big_step B 1];simp only [List.length_append,lift_len38,l1];decide
 have ql : Q.length=3224 := by decide
 apply large39 D Q bnd _ raised _ _ n
 · change 32 ≤ (big B 0).length;omega
 · change 2*(Q.length+2)<(big B 2).length;omega
 · change NoSq (Z ++ (big B 2).take (2*(Q.length+2)))
   rw [show 2*(Q.length+2)=(big B 1).length+6 by omega,shape39];exact cert
#print axioms concreteLeft39

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096
private def c0 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]

private def c1 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]

private def c2 : List ℕ := [1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2]

private def c3 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2]

private def c4 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]

private def c5 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0]

private def c6 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0]

private def c7 : List ℕ := [3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0]

private def c8 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]

private def c9 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]

private def c10 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0]

private def c11 : List ℕ := [2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0]

private def c12 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]

private def c13 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1]

private def c14 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]

private def c15 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3]

private def c16 : List ℕ := [0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]

private def c17 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0]

private def c18 : List ℕ := [1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2]

private def c19 : List ℕ := [1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]

private def c20 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1]

private def c21 : List ℕ := [0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0]

private def c22 : List ℕ := [3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0]

private def c23 : List ℕ := [1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0]

private def c24 : List ℕ := [1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0]

private def c25 : List ℕ := [1, 2, 0, 1, 0, 3]

private def baseD := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24 ++ c25

private def baseWord := center ++ liftLast (big baseD 0)

private def bits0 : ℕ := 78493872667496064115791582487945532951493301732603015465572907271917313767726847992559606029222139328160843139331029045608789302626442419024121798494949168740682065937515110445401807649250791212237092106784378080634723665869302870357898582359507504561502571172740522131685471168690266990428487486011763211233292198440307663481803571414902270902252875883835077823207358253070492373924137054800954174840772621769868400093404830567383958524218272326818087686774590341596560530181485140501687135174062808323254609398332305158582366844872772618391330808948989211206670393337088331333166910165258786141314644181606316385756872889137665288953974101505561715728939862569665336924824830541916694392066184511977343112315589367650356512350344704659006497866020087285014305188363580278264463717944238742011856619244503449225961589982401034842606867843895180777024569917705638185040465229360451964301346943929751731013886449402688318869419847775706623091746335924537304590498

private def bits1 : ℕ := 4117613250220617082882252514194675340180183458440552329997146188280930984351283696098887084730429107527407333754719034949539566843830716220428200011164864129450899107003807806282241944535942586682108116189306111886651326402075326977097937262117989120145633912612910868004840474906288891322224400873193835330816291180131557225359840518951273285264101171057813817648524295288019674422717913449875149242236645642200982894102597306906686260354400821264369963191497797950182470673459864201500604116014204016186105551948233920557552025936168316694124259172494576165443964877955651083438385369904530547479666515131621348780937300849535984182505852729064810139110932613648593832916631707284890417405519463965230725526272190548264342591954380501553528662499955525054189003086121613213847829911316826619776379817897379363287682054067724383791507491437771224345834564552894111006453823147329566594585444522868352524750513749718285555985293166419939261129202316257910202920

private def bits2 : ℕ := 61779270130673477546428949763907905848011863175122291364405787967934651175546232999467303849876350467544925536249042469752782747880047776020008452940240387929071956814836497832261470820779883184295411997326641858320284174196274388594805808178459047794787198238340440123585628420084103248551908868202007800952572225638459119641444145150028775917963690000567088328560342697425177441952484798467769016432471128911872736246128828460052229906026702944635616545483933479166728519929312089474818029228779404720179754552951171573598287227534537485834689428103668611081839111954285082151515167692686269210360096648680954924954466005710509403876740766783564122863834136895603593516748163019452656886662304519139867579208790739259986437739949788733216993333682535349285580690024244605616276257665498307668379883024892556515854384708564743414193732306572613982255891703224125033424915204794397995920241952514079468079846422210661613440812742870922828954921070021888473825280

private theorem shape37 : baseWord = center ++ (((pairs baseD ++ pairs (ruler 3)) ++ pairs [0,1,2,0,1]) ++ (pairs baseD ++ pairs (liftLast (ruler 3)))) := by
  unfold baseWord big positiveCode;rw [lift_pairs,lift_cat _ _ (by simp [show ruler 3 ≠ [] by decide]),lift_cat _ _ (by decide)];simp only [pairs_app]

private theorem v0_0 : (pairs c0).length = 64 := by decide

private theorem v0_1 : plane 0 (pairs c0) = 9838826593909353002 := by decide

private theorem v0_2 : plane 1 (pairs c0) = 2315448936072520328 := by decide

private theorem v0_3 : plane 2 (pairs c0) = 144117387099111424 := by decide

private theorem v1_0 : (pairs c1).length = 64 := by decide

private theorem v1_1 : plane 0 (pairs c1) = 9847263702853126794 := by decide

private theorem v1_2 : plane 1 (pairs c1) = 153694831452498082 := by decide

private theorem v1_3 : plane 2 (pairs c1) = 2305878193585782784 := by decide

private theorem v2_0 : (pairs c2).length = 64 := by decide

private theorem v2_1 : plane 0 (pairs c2) = 9845610554780592296 := by decide

private theorem v2_2 : plane 1 (pairs c2) = 11711762737672653346 := by decide

private theorem v2_3 : plane 2 (pairs c2) = 0 := by decide

private theorem v3_0 : (pairs c3).length = 64 := by decide

private theorem v3_1 : plane 0 (pairs c3) = 11683078549503386274 := by decide

private theorem v3_2 : plane 1 (pairs c3) = 9802234269161629832 := by decide

private theorem v3_3 : plane 2 (pairs c3) = 36029346774777856 := by decide

private theorem v4_0 : (pairs c4).length = 64 := by decide

private theorem v4_1 : plane 0 (pairs c4) = 2461815925713281698 := by decide

private theorem v4_2 : plane 1 (pairs c4) = 9261795744717900328 := by decide

private theorem v4_3 : plane 2 (pairs c4) = 576469548396445696 := by decide

private theorem v5_0 : (pairs c5).length = 64 := by decide

private theorem v5_1 : plane 0 (pairs c5) = 9838826593909353002 := by decide

private theorem v5_2 : plane 1 (pairs c5) = 2315448936072520328 := by decide

private theorem v5_3 : plane 2 (pairs c5) = 144117387099111424 := by decide

private theorem v6_0 : (pairs c6).length = 64 := by decide

private theorem v6_1 : plane 0 (pairs c6) = 12144141706570795658 := by decide

private theorem v6_2 : plane 1 (pairs c6) = 2450558541519005858 := by decide

private theorem v6_3 : plane 2 (pairs c6) = 9007336693694464 := by decide

private theorem v7_0 : (pairs c7).length = 64 := by decide

private theorem v7_1 : plane 0 (pairs c7) = 9838826464523888776 := by decide

private theorem v7_2 : plane 1 (pairs c7) = 144713468969361440 := by decide

private theorem v7_3 : plane 2 (pairs c7) = 2314852407525245442 := by decide

private theorem v8_0 : (pairs c8).length = 64 := by decide

private theorem v8_1 : plane 0 (pairs c8) = 3036167400780761738 := by decide

private theorem v8_2 : plane 1 (pairs c8) = 9836469214671153314 := by decide

private theorem v8_3 : plane 2 (pairs c8) = 2251799813685248 := by decide

private theorem v9_0 : (pairs c9).length = 64 := by decide

private theorem v9_1 : plane 0 (pairs c9) = 11675767476186655266 := by decide

private theorem v9_2 : plane 1 (pairs c9) = 9809554817681623168 := by decide

private theorem v9_3 : plane 2 (pairs c9) = 36028797018963976 := by decide

private theorem v10_0 : (pairs c10).length = 64 := by decide

private theorem v10_1 : plane 0 (pairs c10) = 9982943849911329314 := by decide

private theorem v10_2 : plane 1 (pairs c10) = 2461395465588475912 := by decide

private theorem v10_3 : plane 2 (pairs c10) = 128 := by decide

private theorem v11_0 : (pairs c11).length = 64 := by decide

private theorem v11_1 : plane 0 (pairs c11) = 9982274927678097954 := by decide

private theorem v11_2 : plane 1 (pairs c11) = 2459115523512869514 := by decide

private theorem v11_3 : plane 2 (pairs c11) = 562949953421312 := by decide

private theorem v12_0 : (pairs c12).length = 64 := by decide

private theorem v12_1 : plane 0 (pairs c12) = 12142313905901439624 := by decide

private theorem v12_2 : plane 1 (pairs c12) = 2452388704420405792 := by decide

private theorem v12_3 : plane 2 (pairs c12) = 9007199254740994 := by decide

private theorem v13_0 : (pairs c13).length = 64 := by decide

private theorem v13_1 : plane 0 (pairs c13) = 3036167917762291848 := by decide

private theorem v13_2 : plane 1 (pairs c13) = 9836469103438209538 := by decide

private theorem v13_3 : plane 2 (pairs c13) = 2251799813685280 := by decide

private theorem v14_0 : (pairs c14).length = 64 := by decide

private theorem v14_1 : plane 0 (pairs c14) = 2495601848256965154 := by decide

private theorem v14_2 : plane 1 (pairs c14) = 614752490962978944 := by decide

private theorem v14_3 : plane 2 (pairs c14) = 9223512774343131144 := by decide

private theorem v15_0 : (pairs c15).length = 64 := by decide

private theorem v15_1 : plane 0 (pairs c15) = 3036035427046924962 := by decide

private theorem v15_2 : plane 1 (pairs c15) = 612639634949701768 := by decide

private theorem v15_3 : plane 2 (pairs c15) = 9225623871028725760 := by decide

private theorem v16_0 : (pairs c16).length = 64 := by decide

private theorem v16_1 : plane 0 (pairs c16) = 9982414016295348770 := by decide

private theorem v16_2 : plane 1 (pairs c16) = 2459117275859552264 := by decide

private theorem v16_3 : plane 2 (pairs c16) = 562949953421440 := by decide

private theorem v17_0 : (pairs c17).length = 64 := by decide

private theorem v17_1 : plane 0 (pairs c17) = 12142313905901439624 := by decide

private theorem v17_2 : plane 1 (pairs c17) = 2452388704420405792 := by decide

private theorem v17_3 : plane 2 (pairs c17) = 9007199254740994 := by decide

private theorem v18_0 : (pairs c18).length = 64 := by decide

private theorem v18_1 : plane 0 (pairs c18) = 11719107999332608136 := by decide

private theorem v18_2 : plane 1 (pairs c18) = 9838720903251894786 := by decide

private theorem v18_3 : plane 2 (pairs c18) = 32 := by decide

private theorem v19_0 : (pairs c19).length = 64 := by decide

private theorem v19_1 : plane 0 (pairs c19) = 2495568731919524488 := by decide

private theorem v19_2 : plane 1 (pairs c19) = 614778880878217378 := by decide

private theorem v19_3 : plane 2 (pairs c19) = 9223512774343131136 := by decide

private theorem v20_0 : (pairs c20).length = 64 := by decide

private theorem v20_1 : plane 0 (pairs c20) = 3035578476475359906 := by decide

private theorem v20_2 : plane 1 (pairs c20) = 9836469212959877256 := by decide

private theorem v20_3 : plane 2 (pairs c20) = 2251799813685248 := by decide

private theorem v21_0 : (pairs c21).length = 64 := by decide

private theorem v21_1 : plane 0 (pairs c21) = 9982414016295348770 := by decide

private theorem v21_2 : plane 1 (pairs c21) = 2459117275859552384 := by decide

private theorem v21_3 : plane 2 (pairs c21) = 562949953421320 := by decide

private theorem v22_0 : (pairs c22).length = 64 := by decide

private theorem v22_1 : plane 0 (pairs c22) = 9847272498919017096 := by decide

private theorem v22_2 : plane 1 (pairs c22) = 153688122740744736 := by decide

private theorem v22_3 : plane 2 (pairs c22) = 2305878193585782786 := by decide

private theorem v23_0 : (pairs c23).length = 64 := by decide

private theorem v23_1 : plane 0 (pairs c23) = 9982380893616507048 := by decide

private theorem v23_2 : plane 1 (pairs c23) = 153159908737425442 := by decide

private theorem v23_3 : plane 2 (pairs c23) = 2306405967757181440 := by decide

private theorem v24_0 : (pairs c24).length = 24 := by decide

private theorem v24_1 : plane 0 (pairs c24) = 9079432 := by decide

private theorem v24_2 : plane 1 (pairs c24) = 2662914 := by decide

private theorem v24_3 : plane 2 (pairs c24) = 32 := by decide

private theorem v25_0 : (pairs c25).length = 12 := by decide

private theorem v25_1 : plane 0 (pairs c25) = 552 := by decide

private theorem v25_2 : plane 1 (pairs c25) = 138 := by decide

private theorem v25_3 : plane 2 (pairs c25) = 2048 := by decide

private theorem v26_0 : (center).length = 10 := by decide

private theorem v26_1 : plane 0 (center) = 162 := by decide

private theorem v26_2 : plane 1 (center) = 552 := by decide

private theorem v26_3 : plane 2 (center) = 0 := by decide

private theorem v27_0 : (pairs (ruler 3)).length = 16 := by decide

private theorem v27_1 : plane 0 (pairs (ruler 3)) = 8866 := by decide

private theorem v27_2 : plane 1 (pairs (ruler 3)) = 2184 := by decide

private theorem v27_3 : plane 2 (pairs (ruler 3)) = 32768 := by decide

private theorem v28_0 : (pairs [0,1,2,0,1]).length = 10 := by decide

private theorem v28_1 : plane 0 (pairs [0,1,2,0,1]) = 162 := by decide

private theorem v28_2 : plane 1 (pairs [0,1,2,0,1]) = 552 := by decide

private theorem v28_3 : plane 2 (pairs [0,1,2,0,1]) = 0 := by decide

private theorem v29_0 : (pairs (liftLast (ruler 3))).length = 16 := by decide

private theorem v29_1 : plane 0 (pairs (liftLast (ruler 3))) = 41634 := by decide

private theorem v29_2 : plane 1 (pairs (liftLast (ruler 3))) = 2184 := by decide

private theorem v29_3 : plane 2 (pairs (liftLast (ruler 3))) = 32768 := by decide
set_option exponentiation.threshold 4096

private theorem datum0 : baseWord.length = 3196 := by
  rw [shape37];simp only [baseD,pairs_app,plane_cat,List.length_append,v0_0,v0_1,v0_2,v0_3,v1_0,v1_1,v1_2,v1_3,v2_0,v2_1,v2_2,v2_3,v3_0,v3_1,v3_2,v3_3,v4_0,v4_1,v4_2,v4_3,v5_0,v5_1,v5_2,v5_3,v6_0,v6_1,v6_2,v6_3,v7_0,v7_1,v7_2,v7_3,v8_0,v8_1,v8_2,v8_3,v9_0,v9_1,v9_2,v9_3,v10_0,v10_1,v10_2,v10_3,v11_0,v11_1,v11_2,v11_3,v12_0,v12_1,v12_2,v12_3,v13_0,v13_1,v13_2,v13_3,v14_0,v14_1,v14_2,v14_3,v15_0,v15_1,v15_2,v15_3,v16_0,v16_1,v16_2,v16_3,v17_0,v17_1,v17_2,v17_3,v18_0,v18_1,v18_2,v18_3,v19_0,v19_1,v19_2,v19_3,v20_0,v20_1,v20_2,v20_3,v21_0,v21_1,v21_2,v21_3,v22_0,v22_1,v22_2,v22_3,v23_0,v23_1,v23_2,v23_3,v24_0,v24_1,v24_2,v24_3,v25_0,v25_1,v25_2,v25_3,v26_0,v26_1,v26_2,v26_3,v27_0,v27_1,v27_2,v27_3,v28_0,v28_1,v28_2,v28_3,v29_0,v29_1,v29_2,v29_3] <;> decide

private theorem datum1 : plane 0 baseWord = bits0 := by
  rw [shape37];simp only [baseD,pairs_app,plane_cat,List.length_append,v0_0,v0_1,v0_2,v0_3,v1_0,v1_1,v1_2,v1_3,v2_0,v2_1,v2_2,v2_3,v3_0,v3_1,v3_2,v3_3,v4_0,v4_1,v4_2,v4_3,v5_0,v5_1,v5_2,v5_3,v6_0,v6_1,v6_2,v6_3,v7_0,v7_1,v7_2,v7_3,v8_0,v8_1,v8_2,v8_3,v9_0,v9_1,v9_2,v9_3,v10_0,v10_1,v10_2,v10_3,v11_0,v11_1,v11_2,v11_3,v12_0,v12_1,v12_2,v12_3,v13_0,v13_1,v13_2,v13_3,v14_0,v14_1,v14_2,v14_3,v15_0,v15_1,v15_2,v15_3,v16_0,v16_1,v16_2,v16_3,v17_0,v17_1,v17_2,v17_3,v18_0,v18_1,v18_2,v18_3,v19_0,v19_1,v19_2,v19_3,v20_0,v20_1,v20_2,v20_3,v21_0,v21_1,v21_2,v21_3,v22_0,v22_1,v22_2,v22_3,v23_0,v23_1,v23_2,v23_3,v24_0,v24_1,v24_2,v24_3,v25_0,v25_1,v25_2,v25_3,v26_0,v26_1,v26_2,v26_3,v27_0,v27_1,v27_2,v27_3,v28_0,v28_1,v28_2,v28_3,v29_0,v29_1,v29_2,v29_3] <;> decide

private theorem datum2 : plane 1 baseWord = bits1 := by
  rw [shape37];simp only [baseD,pairs_app,plane_cat,List.length_append,v0_0,v0_1,v0_2,v0_3,v1_0,v1_1,v1_2,v1_3,v2_0,v2_1,v2_2,v2_3,v3_0,v3_1,v3_2,v3_3,v4_0,v4_1,v4_2,v4_3,v5_0,v5_1,v5_2,v5_3,v6_0,v6_1,v6_2,v6_3,v7_0,v7_1,v7_2,v7_3,v8_0,v8_1,v8_2,v8_3,v9_0,v9_1,v9_2,v9_3,v10_0,v10_1,v10_2,v10_3,v11_0,v11_1,v11_2,v11_3,v12_0,v12_1,v12_2,v12_3,v13_0,v13_1,v13_2,v13_3,v14_0,v14_1,v14_2,v14_3,v15_0,v15_1,v15_2,v15_3,v16_0,v16_1,v16_2,v16_3,v17_0,v17_1,v17_2,v17_3,v18_0,v18_1,v18_2,v18_3,v19_0,v19_1,v19_2,v19_3,v20_0,v20_1,v20_2,v20_3,v21_0,v21_1,v21_2,v21_3,v22_0,v22_1,v22_2,v22_3,v23_0,v23_1,v23_2,v23_3,v24_0,v24_1,v24_2,v24_3,v25_0,v25_1,v25_2,v25_3,v26_0,v26_1,v26_2,v26_3,v27_0,v27_1,v27_2,v27_3,v28_0,v28_1,v28_2,v28_3,v29_0,v29_1,v29_2,v29_3] <;> decide

private theorem datum3 : plane 2 baseWord = bits2 := by
  rw [shape37];simp only [baseD,pairs_app,plane_cat,List.length_append,v0_0,v0_1,v0_2,v0_3,v1_0,v1_1,v1_2,v1_3,v2_0,v2_1,v2_2,v2_3,v3_0,v3_1,v3_2,v3_3,v4_0,v4_1,v4_2,v4_3,v5_0,v5_1,v5_2,v5_3,v6_0,v6_1,v6_2,v6_3,v7_0,v7_1,v7_2,v7_3,v8_0,v8_1,v8_2,v8_3,v9_0,v9_1,v9_2,v9_3,v10_0,v10_1,v10_2,v10_3,v11_0,v11_1,v11_2,v11_3,v12_0,v12_1,v12_2,v12_3,v13_0,v13_1,v13_2,v13_3,v14_0,v14_1,v14_2,v14_3,v15_0,v15_1,v15_2,v15_3,v16_0,v16_1,v16_2,v16_3,v17_0,v17_1,v17_2,v17_3,v18_0,v18_1,v18_2,v18_3,v19_0,v19_1,v19_2,v19_3,v20_0,v20_1,v20_2,v20_3,v21_0,v21_1,v21_2,v21_3,v22_0,v22_1,v22_2,v22_3,v23_0,v23_1,v23_2,v23_3,v24_0,v24_1,v24_2,v24_3,v25_0,v25_1,v25_2,v25_3,v26_0,v26_1,v26_2,v26_3,v27_0,v27_1,v27_2,v27_3,v28_0,v28_1,v28_2,v28_3,v29_0,v29_1,v29_2,v29_3] <;> decide

private def okPer (p : ℕ) := check37 bits0 bits1 bits2 3196 p

private theorem per0 : ((List.range 32).all (fun t => okPer (1+t))) = true := by decide

private theorem per32 : ((List.range 32).all (fun t => okPer (33+t))) = true := by decide

private theorem per64 : ((List.range 32).all (fun t => okPer (65+t))) = true := by decide

private theorem per96 : ((List.range 32).all (fun t => okPer (97+t))) = true := by decide

private theorem per128 : ((List.range 32).all (fun t => okPer (129+t))) = true := by decide

private theorem per160 : ((List.range 32).all (fun t => okPer (161+t))) = true := by decide

private theorem per192 : ((List.range 32).all (fun t => okPer (193+t))) = true := by decide

private theorem per224 : ((List.range 32).all (fun t => okPer (225+t))) = true := by decide

private theorem per256 : ((List.range 32).all (fun t => okPer (257+t))) = true := by decide

private theorem per288 : ((List.range 32).all (fun t => okPer (289+t))) = true := by decide

private theorem per320 : ((List.range 32).all (fun t => okPer (321+t))) = true := by decide

private theorem per352 : ((List.range 32).all (fun t => okPer (353+t))) = true := by decide

private theorem per384 : ((List.range 32).all (fun t => okPer (385+t))) = true := by decide

private theorem per416 : ((List.range 32).all (fun t => okPer (417+t))) = true := by decide

private theorem per448 : ((List.range 32).all (fun t => okPer (449+t))) = true := by decide

private theorem per480 : ((List.range 32).all (fun t => okPer (481+t))) = true := by decide

private theorem per512 : ((List.range 32).all (fun t => okPer (513+t))) = true := by decide

private theorem per544 : ((List.range 32).all (fun t => okPer (545+t))) = true := by decide

private theorem per576 : ((List.range 32).all (fun t => okPer (577+t))) = true := by decide

private theorem per608 : ((List.range 32).all (fun t => okPer (609+t))) = true := by decide

private theorem per640 : ((List.range 32).all (fun t => okPer (641+t))) = true := by decide

private theorem per672 : ((List.range 32).all (fun t => okPer (673+t))) = true := by decide

private theorem per704 : ((List.range 32).all (fun t => okPer (705+t))) = true := by decide

private theorem per736 : ((List.range 32).all (fun t => okPer (737+t))) = true := by decide

private theorem per768 : ((List.range 32).all (fun t => okPer (769+t))) = true := by decide

private theorem per800 : ((List.range 32).all (fun t => okPer (801+t))) = true := by decide

private theorem per832 : ((List.range 32).all (fun t => okPer (833+t))) = true := by decide

private theorem per864 : ((List.range 32).all (fun t => okPer (865+t))) = true := by decide

private theorem per896 : ((List.range 32).all (fun t => okPer (897+t))) = true := by decide

private theorem per928 : ((List.range 32).all (fun t => okPer (929+t))) = true := by decide

private theorem per960 : ((List.range 32).all (fun t => okPer (961+t))) = true := by decide

private theorem per992 : ((List.range 32).all (fun t => okPer (993+t))) = true := by decide

private theorem per1024 : ((List.range 32).all (fun t => okPer (1025+t))) = true := by decide

private theorem per1056 : ((List.range 32).all (fun t => okPer (1057+t))) = true := by decide

private theorem per1088 : ((List.range 32).all (fun t => okPer (1089+t))) = true := by decide

private theorem per1120 : ((List.range 32).all (fun t => okPer (1121+t))) = true := by decide

private theorem per1152 : ((List.range 32).all (fun t => okPer (1153+t))) = true := by decide

private theorem per1184 : ((List.range 32).all (fun t => okPer (1185+t))) = true := by decide

private theorem per1216 : ((List.range 32).all (fun t => okPer (1217+t))) = true := by decide

private theorem per1248 : ((List.range 32).all (fun t => okPer (1249+t))) = true := by decide

private theorem per1280 : ((List.range 32).all (fun t => okPer (1281+t))) = true := by decide

private theorem per1312 : ((List.range 32).all (fun t => okPer (1313+t))) = true := by decide

private theorem per1344 : ((List.range 32).all (fun t => okPer (1345+t))) = true := by decide

private theorem per1376 : ((List.range 32).all (fun t => okPer (1377+t))) = true := by decide

private theorem per1408 : ((List.range 32).all (fun t => okPer (1409+t))) = true := by decide

private theorem per1440 : ((List.range 32).all (fun t => okPer (1441+t))) = true := by decide

private theorem per1472 : ((List.range 32).all (fun t => okPer (1473+t))) = true := by decide

private theorem per1504 : ((List.range 32).all (fun t => okPer (1505+t))) = true := by decide

private theorem per1536 : ((List.range 32).all (fun t => okPer (1537+t))) = true := by decide

private theorem per1568 : ((List.range 30).all (fun t => okPer (1569+t))) = true := by decide

private theorem allPer (p : ℕ) (hp : 0<p) (hl : p≤1598) : okPer p := by
  by_cases e0 : p ≤ 32
  · simpa only [show 1+(p-1)=p by omega] using List.all_eq_true.mp per0 (p-1) (List.mem_range.mpr (by omega))
  by_cases e32 : p ≤ 64
  · simpa only [show 33+(p-33)=p by omega] using List.all_eq_true.mp per32 (p-33) (List.mem_range.mpr (by omega))
  by_cases e64 : p ≤ 96
  · simpa only [show 65+(p-65)=p by omega] using List.all_eq_true.mp per64 (p-65) (List.mem_range.mpr (by omega))
  by_cases e96 : p ≤ 128
  · simpa only [show 97+(p-97)=p by omega] using List.all_eq_true.mp per96 (p-97) (List.mem_range.mpr (by omega))
  by_cases e128 : p ≤ 160
  · simpa only [show 129+(p-129)=p by omega] using List.all_eq_true.mp per128 (p-129) (List.mem_range.mpr (by omega))
  by_cases e160 : p ≤ 192
  · simpa only [show 161+(p-161)=p by omega] using List.all_eq_true.mp per160 (p-161) (List.mem_range.mpr (by omega))
  by_cases e192 : p ≤ 224
  · simpa only [show 193+(p-193)=p by omega] using List.all_eq_true.mp per192 (p-193) (List.mem_range.mpr (by omega))
  by_cases e224 : p ≤ 256
  · simpa only [show 225+(p-225)=p by omega] using List.all_eq_true.mp per224 (p-225) (List.mem_range.mpr (by omega))
  by_cases e256 : p ≤ 288
  · simpa only [show 257+(p-257)=p by omega] using List.all_eq_true.mp per256 (p-257) (List.mem_range.mpr (by omega))
  by_cases e288 : p ≤ 320
  · simpa only [show 289+(p-289)=p by omega] using List.all_eq_true.mp per288 (p-289) (List.mem_range.mpr (by omega))
  by_cases e320 : p ≤ 352
  · simpa only [show 321+(p-321)=p by omega] using List.all_eq_true.mp per320 (p-321) (List.mem_range.mpr (by omega))
  by_cases e352 : p ≤ 384
  · simpa only [show 353+(p-353)=p by omega] using List.all_eq_true.mp per352 (p-353) (List.mem_range.mpr (by omega))
  by_cases e384 : p ≤ 416
  · simpa only [show 385+(p-385)=p by omega] using List.all_eq_true.mp per384 (p-385) (List.mem_range.mpr (by omega))
  by_cases e416 : p ≤ 448
  · simpa only [show 417+(p-417)=p by omega] using List.all_eq_true.mp per416 (p-417) (List.mem_range.mpr (by omega))
  by_cases e448 : p ≤ 480
  · simpa only [show 449+(p-449)=p by omega] using List.all_eq_true.mp per448 (p-449) (List.mem_range.mpr (by omega))
  by_cases e480 : p ≤ 512
  · simpa only [show 481+(p-481)=p by omega] using List.all_eq_true.mp per480 (p-481) (List.mem_range.mpr (by omega))
  by_cases e512 : p ≤ 544
  · simpa only [show 513+(p-513)=p by omega] using List.all_eq_true.mp per512 (p-513) (List.mem_range.mpr (by omega))
  by_cases e544 : p ≤ 576
  · simpa only [show 545+(p-545)=p by omega] using List.all_eq_true.mp per544 (p-545) (List.mem_range.mpr (by omega))
  by_cases e576 : p ≤ 608
  · simpa only [show 577+(p-577)=p by omega] using List.all_eq_true.mp per576 (p-577) (List.mem_range.mpr (by omega))
  by_cases e608 : p ≤ 640
  · simpa only [show 609+(p-609)=p by omega] using List.all_eq_true.mp per608 (p-609) (List.mem_range.mpr (by omega))
  by_cases e640 : p ≤ 672
  · simpa only [show 641+(p-641)=p by omega] using List.all_eq_true.mp per640 (p-641) (List.mem_range.mpr (by omega))
  by_cases e672 : p ≤ 704
  · simpa only [show 673+(p-673)=p by omega] using List.all_eq_true.mp per672 (p-673) (List.mem_range.mpr (by omega))
  by_cases e704 : p ≤ 736
  · simpa only [show 705+(p-705)=p by omega] using List.all_eq_true.mp per704 (p-705) (List.mem_range.mpr (by omega))
  by_cases e736 : p ≤ 768
  · simpa only [show 737+(p-737)=p by omega] using List.all_eq_true.mp per736 (p-737) (List.mem_range.mpr (by omega))
  by_cases e768 : p ≤ 800
  · simpa only [show 769+(p-769)=p by omega] using List.all_eq_true.mp per768 (p-769) (List.mem_range.mpr (by omega))
  by_cases e800 : p ≤ 832
  · simpa only [show 801+(p-801)=p by omega] using List.all_eq_true.mp per800 (p-801) (List.mem_range.mpr (by omega))
  by_cases e832 : p ≤ 864
  · simpa only [show 833+(p-833)=p by omega] using List.all_eq_true.mp per832 (p-833) (List.mem_range.mpr (by omega))
  by_cases e864 : p ≤ 896
  · simpa only [show 865+(p-865)=p by omega] using List.all_eq_true.mp per864 (p-865) (List.mem_range.mpr (by omega))
  by_cases e896 : p ≤ 928
  · simpa only [show 897+(p-897)=p by omega] using List.all_eq_true.mp per896 (p-897) (List.mem_range.mpr (by omega))
  by_cases e928 : p ≤ 960
  · simpa only [show 929+(p-929)=p by omega] using List.all_eq_true.mp per928 (p-929) (List.mem_range.mpr (by omega))
  by_cases e960 : p ≤ 992
  · simpa only [show 961+(p-961)=p by omega] using List.all_eq_true.mp per960 (p-961) (List.mem_range.mpr (by omega))
  by_cases e992 : p ≤ 1024
  · simpa only [show 993+(p-993)=p by omega] using List.all_eq_true.mp per992 (p-993) (List.mem_range.mpr (by omega))
  by_cases e1024 : p ≤ 1056
  · simpa only [show 1025+(p-1025)=p by omega] using List.all_eq_true.mp per1024 (p-1025) (List.mem_range.mpr (by omega))
  by_cases e1056 : p ≤ 1088
  · simpa only [show 1057+(p-1057)=p by omega] using List.all_eq_true.mp per1056 (p-1057) (List.mem_range.mpr (by omega))
  by_cases e1088 : p ≤ 1120
  · simpa only [show 1089+(p-1089)=p by omega] using List.all_eq_true.mp per1088 (p-1089) (List.mem_range.mpr (by omega))
  by_cases e1120 : p ≤ 1152
  · simpa only [show 1121+(p-1121)=p by omega] using List.all_eq_true.mp per1120 (p-1121) (List.mem_range.mpr (by omega))
  by_cases e1152 : p ≤ 1184
  · simpa only [show 1153+(p-1153)=p by omega] using List.all_eq_true.mp per1152 (p-1153) (List.mem_range.mpr (by omega))
  by_cases e1184 : p ≤ 1216
  · simpa only [show 1185+(p-1185)=p by omega] using List.all_eq_true.mp per1184 (p-1185) (List.mem_range.mpr (by omega))
  by_cases e1216 : p ≤ 1248
  · simpa only [show 1217+(p-1217)=p by omega] using List.all_eq_true.mp per1216 (p-1217) (List.mem_range.mpr (by omega))
  by_cases e1248 : p ≤ 1280
  · simpa only [show 1249+(p-1249)=p by omega] using List.all_eq_true.mp per1248 (p-1249) (List.mem_range.mpr (by omega))
  by_cases e1280 : p ≤ 1312
  · simpa only [show 1281+(p-1281)=p by omega] using List.all_eq_true.mp per1280 (p-1281) (List.mem_range.mpr (by omega))
  by_cases e1312 : p ≤ 1344
  · simpa only [show 1313+(p-1313)=p by omega] using List.all_eq_true.mp per1312 (p-1313) (List.mem_range.mpr (by omega))
  by_cases e1344 : p ≤ 1376
  · simpa only [show 1345+(p-1345)=p by omega] using List.all_eq_true.mp per1344 (p-1345) (List.mem_range.mpr (by omega))
  by_cases e1376 : p ≤ 1408
  · simpa only [show 1377+(p-1377)=p by omega] using List.all_eq_true.mp per1376 (p-1377) (List.mem_range.mpr (by omega))
  by_cases e1408 : p ≤ 1440
  · simpa only [show 1409+(p-1409)=p by omega] using List.all_eq_true.mp per1408 (p-1409) (List.mem_range.mpr (by omega))
  by_cases e1440 : p ≤ 1472
  · simpa only [show 1441+(p-1441)=p by omega] using List.all_eq_true.mp per1440 (p-1441) (List.mem_range.mpr (by omega))
  by_cases e1472 : p ≤ 1504
  · simpa only [show 1473+(p-1473)=p by omega] using List.all_eq_true.mp per1472 (p-1473) (List.mem_range.mpr (by omega))
  by_cases e1504 : p ≤ 1536
  · simpa only [show 1505+(p-1505)=p by omega] using List.all_eq_true.mp per1504 (p-1505) (List.mem_range.mpr (by omega))
  by_cases e1536 : p ≤ 1568
  · simpa only [show 1537+(p-1537)=p by omega] using List.all_eq_true.mp per1536 (p-1537) (List.mem_range.mpr (by omega))
  by_cases e1568 : p ≤ 1598
  · simpa only [show 1569+(p-1569)=p by omega] using List.all_eq_true.mp per1568 (p-1569) (List.mem_range.mpr (by omega))
  omega

private theorem actualBase37 : NoSq baseWord := by
  apply finite_sound;intro p hp hb;rw [datum1,datum2,datum3,datum0];rw [datum0] at hb;apply allPer p hp;omega

private def Forced (p : List ℕ) : List ℕ → Prop
  | [] => True
  | c::cs => (∀ b < c, EndsSq (p ++ [b])) ∧ Forced (p ++ [c]) cs

private theorem noSq_ends {w : List ℕ} (h : NoSq w) : ¬ EndsSq w := by
 intro ⟨p,hp,hb,he⟩;apply h (w.length-2*p) p hp (by omega);intro i ha hi
 let t:=i-(w.length-2*p)
 have ht : t<p := by dsimp [t];omega
 have e:=congrArg (fun l : List ℕ => l[t]?) he
 simp only [List.getElem?_drop,List.getElem?_take_of_lt ht] at e
 rw [show w.length-p+t=i+p by dsimp [t];omega,show w.length-2*p+t=i by dsimp [t];omega] at e
 exact e.symm

private theorem noSq_pre {u v : List ℕ} (h : NoSq (u++v)) : NoSq u := by
 intro a p hp hb he;apply h a p hp (by simp; omega);intro i ha hi
 simpa only [List.getElem?_append_left (show i<u.length by omega), List.getElem?_append_left (show i+p<u.length by omega)] using he i ha hi

private theorem greedy_steps {init : List ℕ} (m : ℕ) (v : List ℕ) (hf : Forced (word init m) v) (hs : NoSq (word init m ++ v)) : word init (m+v.length) = word init m ++ v := by
 induction v generalizing m with
 | nil => simp
 | cons c cs ih =>
   have hc : NoSq ((word init m ++ [c]) ++ cs) := by simpa using hs
   have e : next (word init m) = c := le_antisymm (Nat.sInf_le (s:={b : ℕ | ¬ EndsSq (word init m ++ [b])}) (noSq_ends (noSq_pre hc))) (by by_contra! h;exact next_ok _ (hf.1 _ h))
   have ee : word init (m+1) = word init m ++ [c] := by simp only [word,e]
   have out:=ih (m+1) (ee ▸ hf.2) (ee ▸ hc)
   rw [ee] at out;simpa [Nat.add_assoc,Nat.add_comm 1] using out

private theorem ends_pad (p w : List ℕ) (h : EndsSq w) : EndsSq (p++w) := by
  induction p with | nil => exact h | cons k t ih => exact ends_mono k _ ih

private theorem force_center (p : List ℕ) (hb : EndsSq (p ++ rot)) : Forced p center := by
  simp only [center, Forced, Nat.not_lt_zero, false_implies, implies_true, forall_const, true_and,List.append_assoc,List.cons_append,List.nil_append] 
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | apply ends_pad p _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩ | exact ⟨4,by decide,by decide,by decide⟩

private theorem lemma42 (d : List ℕ) (n : ℕ) : Forced (liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)) center := force_center _ (blocked_rot d n)

private def gHead : List ℕ := [0,1,0,2,0,3,0,1]

private theorem gBlocked (d : List ℕ) (n : ℕ) (p : List ℕ) :
    Forced ((p ++ [2]) ++ big (d++[2,0,1,0,3]) (n+1)) (gHead ++ [2]) := by
  let h := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
  rw [big_step]; change Forced ((p ++ [2]) ++ ((h ++ center) ++ h)) (gHead ++ [2])
  let ctx := (p ++ [2]) ++ ((h ++ center) ++ h)
  have hb : EndsSq (ctx ++ rot) := by
    change EndsSq (((p ++ [2]) ++ ((h ++ center) ++ h)) ++ rot)
    have he : EndsSq (h ++ rot) := blocked_rot d n
    have he2 : EndsSq (((p ++ [2]) ++ (h ++ center)) ++ (h ++ rot)) := ends_pad _ _ he
    simpa only [List.append_assoc] using he2
  have hz : EndsSq (ctx ++ (gHead ++ [0])) := by
    let t := [2] ++ h ++ (gHead ++ [0])
    have hh := ends_twice p t (by simp [t])
    simpa only [t,ctx,gHead,center,List.append_assoc,List.cons_append,List.nil_append] using hh
  change Forced ctx (gHead ++ [2])
  simp only [gHead, List.cons_append,List.nil_append, Forced, Nat.not_lt_zero, false_implies, implies_true, true_and,List.append_assoc]
  repeat' apply And.intro
  all_goals try exact True.intro
  all_goals intro m hm; interval_cases m
  all_goals first | exact hb | exact hz | apply ends_pad ctx _; first | exact ⟨1,by decide,by decide,by decide⟩ | exact ⟨2,by decide,by decide,by decide⟩

private theorem ends_decompose {w : List ℕ} (h : EndsSq w) : ∃ p t, t ≠ [] ∧ w = p ++ t ++ t := by
  obtain ⟨l,hl,hn,he⟩ := h
  let p := w.take (w.length-2*l)
  let t := (w.drop (w.length-2*l)).take l
  have split : w = p ++ w.drop (w.length-2*l) := (List.take_append_drop ..).symm
  have ed : (w.drop (w.length-2*l)).drop l = t := by rw [List.drop_drop,show w.length-2*l+l=w.length-l by omega]; exact he
  have et : w.drop (w.length-2*l) = t ++ t := by
    conv_rhs => rhs; rw [← ed]
    exact (List.take_append_drop l _).symm
  refine ⟨p,t,?_,by simpa only [List.append_assoc] using split.trans (congrArg (p++·) et)⟩
  intro ht; have hh := congrArg List.length ht; simp [t] at hh; omega

private theorem ends_pairs {w : List ℕ} (h : EndsSq w) : EndsSq (pairs w) := by
  obtain ⟨p,t,ht,rfl⟩ := ends_decompose h
  rw [pairs_app,pairs_app]; apply ends_twice; cases t with | nil => contradiction | cons _ _ => simp [pairs]

private theorem force_pairs {p v} (h : Forced p v) : Forced (pairs p) (pairs v) := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := h
    change (_ ∧ _ ∧ _)
    refine ⟨by omega, ?_, ?_⟩
    · intro b hb; cases b with
      | zero => simpa only [List.append_assoc,List.cons_append,List.nil_append] using ends_twice (pairs p) [0] (by decide)
      | succ b => simpa [pairs_app,pairs,List.append_assoc] using ends_pairs (hx b (by omega))
    · simpa [pairs_app,pairs,List.append_assoc] using ih ht

private theorem force_ruler (n : ℕ) : Forced [] (ruler n) := by
  induction n with
  | zero => exact ⟨by omega, trivial⟩
  | succ n ih => exact force_pairs ih

private theorem force_pad {p v} (h : Forced p v) (u) : Forced (u++p) v := by
  induction v generalizing p with
  | nil => trivial
  | cons x xs ih => exact ⟨fun b hb => by simpa only [List.append_assoc] using ends_pad u _ (h.1 b hb), by simpa only [List.append_assoc] using ih h.2⟩

private theorem force_cat {p u v} : Forced p (u++v) ↔ Forced p u ∧ Forced (p++u) v := by
  induction u generalizing p with
  | nil => simp [Forced]
  | cons x xs ih => simp only [List.cons_append, Forced, ih,List.append_assoc,List.cons_append,List.nil_append,and_assoc]

private theorem force_raise {p u : List ℕ} {m} (hf : Forced p (u++[m])) (he : EndsSq (p++u++[m])) : Forced p (u++[m+1]) := by
  obtain ⟨hu, hm⟩ := force_cat.mp hf
  refine force_cat.mpr ⟨hu, fun b hb => ?_, trivial⟩
  by_cases e : b=m
  · simpa [e] using he
  · exact hm.1 b (by omega)

private theorem raised_double {p v : List ℕ} (h : Forced p v) (hp : EndsSq (p++v)) : Forced p (liftLast v) := by
  induction v using List.reverseRecOn with
  | nil => trivial
  | append_singleton u x ih =>
    rw [show liftLast (u++[x]) = u++[x+1] from List.modifyLast_concat _ _ _]
    exact force_raise h (by simpa only [List.append_assoc] using hp)

private theorem lemma43_ind (d : List ℕ) (base : Forced center (liftLast (big (d++[2,0,1,0,3]) 0))) (n : ℕ) : Forced center (liftLast (big (d++[2,0,1,0,3]) n)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let v := liftLast (big (d++[2,0,1,0,3]) n) ++ ruler (n+5)
    have hv : Forced center v := force_cat.mpr ⟨ih, by simpa using force_pad (force_ruler (n+5)) (center ++ liftLast (big (d++[2,0,1,0,3]) n))⟩
    have hc : Forced (center++v) center := force_pad (lemma42 d n) center
    have hv2 : Forced ((center++v)++center) v := force_pad hv (center++v)
    rw [big_step]; change Forced center (liftLast ((v ++ center) ++ v)); apply raised_double
    · exact force_cat.mpr ⟨force_cat.mpr ⟨hv,hc⟩, by simpa only [List.append_assoc] using hv2⟩
    · have hh := ends_twice [] (center ++ v) (by simp [center])
      simpa only [List.nil_append,List.append_assoc] using hh


-- A certificate lists square half-lengths in increasing candidate-letter order.

private def certRow (w : List ℕ) (m : ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => (decide (0 < k ∧ (((m::w).drop k).take k).length = k) && decide ((m::w).take k = ((m::w).drop k).take k)) && certRow w (m+1) ks

private def certBlock (w : List ℕ) : List (List ℕ) → Bool
  | [] => true
  | ks::rs => certRow w 0 ks && certBlock (ks.length :: w) rs

private theorem sq_rev {p : List ℕ} {k} (hk : 0 < k ∧ 2*k ≤ p.length) (he : p.take k = (p.drop k).take k) : EndsSq p.reverse := by
  let t := p.take k
  have e : p = t ++ t ++ p.drop (k+k) := by
    conv_rhs => lhs; rhs; change p.take k; rw [he]
    simp [t,List.append_assoc,← List.drop_drop]
  have hn : t.reverse ≠ [] := by intro h; have hh := congrArg List.length h; simp only [List.length_reverse,t,List.length_take,List.length_nil] at hh; omega
  have eqr := congrArg List.reverse e
  simp only [List.reverse_append] at eqr
  rw [eqr, ← List.append_assoc]; exact ends_twice _ _ hn

private theorem row_sound {w a ks} (h : certRow w a ks) : ∀ b, a ≤ b → b < a+ks.length → EndsSq ((b::w).reverse) := by
  induction ks generalizing a with
  | nil => intro b hab hlt; simp at hlt; omega
  | cons k ks ih =>
    simp only [certRow,Bool.and_eq_true,decide_eq_true_eq] at h
    intro b hab hlt; by_cases he : b=a
    · subst b; apply sq_rev _ h.1.2
      have hz := h.1.1.2
      simp only [List.length_take,List.length_drop] at hz
      exact ⟨h.1.1.1, by omega⟩
    · apply ih h.2 b <;> simp_all <;> omega

private theorem block_sound {w rs} (h : certBlock w rs) : Forced w.reverse (rs.map List.length) := by
  induction rs generalizing w with
  | nil => trivial
  | cons ks rs ih =>
    simp only [certBlock,Bool.and_eq_true] at h
    refine ⟨fun b hb => ?_, ?_⟩
    · simpa using row_sound h.1 b (Nat.zero_le _) (by simpa using hb)
    · simpa using ih h.2
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private def d43 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]

private def w0 : List ℕ := [0,1,2,0,1]

private def u0 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]

private def ks0 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

private def w1 := w0 ++ u0

private theorem fv0 : Forced w0 u0 := by
  have h : certBlock (w0.reverse) ks0 := by decide
  have e : ks0.map List.length = u0 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u1 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2]

private def ks1 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]

private def w2 := w1 ++ u1

private theorem fv1 : Forced w1 u1 := by
  have h : certBlock (w1.reverse) ks1 := by decide
  have e : ks1.map List.length = u1 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u2 : List ℕ := [0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2]

private def ks2 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]

private def w3 := w2 ++ u2

private theorem fv2 : Forced w2 u2 := by
  have h : certBlock (w2.reverse) ks2 := by decide
  have e : ks2.map List.length = u2 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u3 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1]

private def ks3 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]

private def w4 := w3 ++ u3

private theorem fv3 : Forced w3 u3 := by
  have h : certBlock (w3.reverse) ks3 := by decide
  have e : ks3.map List.length = u3 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u4 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0]

private def ks4 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

private def w5 := w4 ++ u4

private theorem fv4 : Forced w4 u4 := by
  have h : certBlock (w4.reverse) ks4 := by decide
  have e : ks4.map List.length = u4 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u5 : List ℕ := [1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0]

private def ks5 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], []]

private def w6 := w5 ++ u5

private theorem fv5 : Forced w5 u5 := by
  have h : certBlock (w5.reverse) ks5 := by decide
  have e : ks5.map List.length = u5 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u6 : List ℕ := [2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0]

private def ks6 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], []]

private def w7 := w6 ++ u6

private theorem fv6 : Forced w6 u6 := by
  have h : certBlock (w6.reverse) ks6 := by decide
  have e : ks6.map List.length = u6 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u7 : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2]

private def ks7 : List (List ℕ) := [[1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]

private def w8 := w7 ++ u7

private theorem fv7 : Forced w7 u7 := by
  have h : certBlock (w7.reverse) ks7 := by decide
  have e : ks7.map List.length = u7 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u8 : List ℕ := [0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0]

private def ks8 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], []]

private def w9 := w8 ++ u8

private theorem fv8 : Forced w8 u8 := by
  have h : certBlock (w8.reverse) ks8 := by decide
  have e : ks8.map List.length = u8 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u9 : List ℕ := [2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

private def ks9 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w10 := w9 ++ u9

private theorem fv9 : Forced w9 u9 := by
  have h : certBlock (w9.reverse) ks9 := by decide
  have e : ks9.map List.length = u9 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u10 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]

private def ks10 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

private def w11 := w10 ++ u10

private theorem fv10 : Forced w10 u10 := by
  have h : certBlock (w10.reverse) ks10 := by decide
  have e : ks10.map List.length = u10 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u11 : List ℕ := [2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3]

private def ks11 : List (List ℕ) := [[1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

private def w12 := w11 ++ u11

private theorem fv11 : Forced w11 u11 := by
  have h : certBlock (w11.reverse) ks11 := by decide
  have e : ks11.map List.length = u11 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u12 : List ℕ := [0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1]

private def ks12 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1]]

private def w13 := w12 ++ u12

private theorem fv12 : Forced w12 u12 := by
  have h : certBlock (w12.reverse) ks12 := by decide
  have e : ks12.map List.length = u12 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u13 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

private def ks13 : List (List ℕ) := [[26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w14 := w13 ++ u13

private theorem fv13 : Forced w13 u13 := by
  have h : certBlock (w13.reverse) ks13 := by decide
  have e : ks13.map List.length = u13 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u14 : List ℕ := [0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0]

private def ks14 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

private def w15 := w14 ++ u14

private theorem fv14 : Forced w14 u14 := by
  have h : certBlock (w14.reverse) ks14 := by decide
  have e : ks14.map List.length = u14 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u15 : List ℕ := [2, 1, 0, 2, 0, 1, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3]

private def ks15 : List (List ℕ) := [[1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

private def w16 := w15 ++ u15

private theorem fv15 : Forced w15 u15 := by
  have h : certBlock (w15.reverse) ks15 := by decide
  have e : ks15.map List.length = u15 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u16 : List ℕ := [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1]

private def ks16 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1]]

private def w17 := w16 ++ u16

private theorem fv16 : Forced w16 u16 := by
  have h : certBlock (w16.reverse) ks16 := by decide
  have e : ks16.map List.length = u16 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u17 : List ℕ := [2, 0, 2, 1, 0, 1, 2, 0, 1, 0, 2, 0, 1, 2, 0, 2, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1, 2, 0, 1]

private def ks17 : List (List ℕ) := [[8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w18 := w17 ++ u17

private theorem fv17 : Forced w17 u17 := by
  have h : certBlock (w17.reverse) ks17 := by decide
  have e : ks17.map List.length = u17 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u18 : List ℕ := [0, 2, 0, 1, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 0, 2, 0, 3, 0, 1, 0, 2, 0, 1, 0]

private def ks18 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], []]

private def w19 := w18 ++ u18

private theorem fv18 : Forced w18 u18 := by
  have h : certBlock (w18.reverse) ks18 := by decide
  have e : ks18.map List.length = u18 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u19 : List ℕ := [3, 0, 1, 0, 2, 0, 3, 0, 1, 0, 3, 0, 2, 0, 1, 2, 0, 2, 1, 0, 1]

private def ks19 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1]]

private def w20 := w19 ++ u19

private theorem fv19 : Forced w19 u19 := by
  have h : certBlock (w19.reverse) ks19 := by decide
  have e : ks19.map List.length = u19 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u20 : List ℕ := [2, 0, 1, 0, 3]

private def ks20 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2, 255]]

private def w21 := w20 ++ u20

private theorem fv20 : Forced w20 u20 := by
  have h : certBlock (w20.reverse) ks20 := by decide
  have e : ks20.map List.length = u20 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u21 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 3]

private def ks21 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

private def w22 := w21 ++ u21

private theorem fv21 : Forced w21 u21 := by
  have h : certBlock (w21.reverse) ks21 := by decide
  have e : ks21.map List.length = u21 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u22 : List ℕ := [0, 1, 2, 0, 1]

private def ks22 : List (List ℕ) := [[], [1], [8, 1], [], [1]]

private def w23 := w22 ++ u22

private theorem fv22 : Forced w22 u22 := by
  have h : certBlock (w22.reverse) ks22 := by decide
  have e : ks22.map List.length = u22 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks23 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 13, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

private def w24 := w23 ++ u0

private theorem fv23 : Forced w23 u0 := by
  have h : certBlock (w23.reverse) ks23 := by decide
  have e : ks23.map List.length = u0 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks24 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2]]

private def w25 := w24 ++ u1

private theorem fv24 : Forced w24 u1 := by
  have h : certBlock (w24.reverse) ks24 := by decide
  have e : ks24.map List.length = u1 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks25 : List (List ℕ) := [[], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2]]

private def w26 := w25 ++ u2

private theorem fv25 : Forced w25 u2 := by
  have h : certBlock (w25.reverse) ks25 := by decide
  have e : ks25.map List.length = u2 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks26 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1]]

private def w27 := w26 ++ u3

private theorem fv26 : Forced w26 u3 := by
  have h : certBlock (w26.reverse) ks26 := by decide
  have e : ks26.map List.length = u3 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks27 : List (List ℕ) := [[], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], []]

private def w28 := w27 ++ u4

private theorem fv27 : Forced w27 u4 := by
  have h : certBlock (w27.reverse) ks27 := by decide
  have e : ks27.map List.length = u4 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks28 : List (List ℕ) := [[1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], []]

private def w29 := w28 ++ u5

private theorem fv28 : Forced w28 u5 := by
  have h : certBlock (w28.reverse) ks28 := by decide
  have e : ks28.map List.length = u5 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks29 : List (List ℕ) := [[1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], []]

private def w30 := w29 ++ u6

private theorem fv29 : Forced w29 u6 := by
  have h : certBlock (w29.reverse) ks29 := by decide
  have e : ks29.map List.length = u6 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks30 : List (List ℕ) := [[1, 13], [2, 6, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2]]

private def w31 := w30 ++ u7

private theorem fv30 : Forced w30 u7 := by
  have h : certBlock (w30.reverse) ks30 := by decide
  have e : ks30.map List.length = u7 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks31 : List (List ℕ) := [[], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], []]

private def w32 := w31 ++ u8

private theorem fv31 : Forced w31 u8 := by
  have h : certBlock (w31.reverse) ks31 := by decide
  have e : ks31.map List.length = u8 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks32 : List (List ℕ) := [[1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w33 := w32 ++ u9

private theorem fv32 : Forced w32 u9 := by
  have h : certBlock (w32.reverse) ks32 := by decide
  have e : ks32.map List.length = u9 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks33 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

private def w34 := w33 ++ u10

private theorem fv33 : Forced w33 u10 := by
  have h : certBlock (w33.reverse) ks33 := by decide
  have e : ks33.map List.length = u10 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks34 : List (List ℕ) := [[1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

private def w35 := w34 ++ u11

private theorem fv34 : Forced w34 u11 := by
  have h : certBlock (w34.reverse) ks34 := by decide
  have e : ks34.map List.length = u11 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks35 : List (List ℕ) := [[], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1]]

private def w36 := w35 ++ u12

private theorem fv35 : Forced w35 u12 := by
  have h : certBlock (w35.reverse) ks35 := by decide
  have e : ks35.map List.length = u12 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks36 : List (List ℕ) := [[26, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 261, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w37 := w36 ++ u13

private theorem fv36 : Forced w36 u13 := by
  have h : certBlock (w36.reverse) ks36 := by decide
  have e : ks36.map List.length = u13 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks37 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], []]

private def w38 := w37 ++ u14

private theorem fv37 : Forced w37 u14 := by
  have h : certBlock (w37.reverse) ks37 := by decide
  have e : ks37.map List.length = u14 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks38 : List (List ℕ) := [[1, 3], [2], [], [1, 34], [], [1], [], [1, 2], [4], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4]]

private def w39 := w38 ++ u15

private theorem fv38 : Forced w38 u15 := by
  have h : certBlock (w38.reverse) ks38 := by decide
  have e : ks38.map List.length = u15 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks39 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2], [], [1], [2, 1, 13], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1]]

private def w40 := w39 ++ u16

private theorem fv39 : Forced w39 u16 := by
  have h : certBlock (w39.reverse) ks39 := by decide
  have e : ks39.map List.length = u16 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks40 : List (List ℕ) := [[8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1], [], [1, 2], [], [1], [4, 1], [], [1, 3], [2, 34, 1], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1], [8, 1], [], [1, 3], [2], [], [1], [2, 1], [], [1]]

private def w41 := w40 ++ u17

private theorem fv40 : Forced w40 u17 := by
  have h : certBlock (w40.reverse) ks40 := by decide
  have e : ks40.map List.length = u17 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks41 : List (List ℕ) := [[], [1, 2], [], [1], [4, 1], [], [1, 3, 31], [], [1], [], [1, 2], [], [1], [], [1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [], [1, 2], [], [1, 4, 2], [], [1], [], [1, 2], [], [1], []]

private def w42 := w41 ++ u18

private theorem fv41 : Forced w41 u18 := by
  have h : certBlock (w41.reverse) ks41 := by decide
  have e : ks41.map List.length = u18 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks42 : List (List ℕ) := [[1, 2, 4], [], [1], [], [1, 2], [], [1, 8, 2], [], [1], [], [1, 2, 6], [], [1, 4], [], [1], [26, 1], [], [1, 3], [2], [], [1]]

private def w43 := w42 ++ u19

private theorem fv42 : Forced w42 u19 := by
  have h : certBlock (w42.reverse) ks42 := by decide
  have e : ks42.map List.length = u19 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def ks43 : List (List ℕ) := [[2, 1], [], [1], [], [1, 2, 255]]

private def w44 := w43 ++ u20

private theorem fv43 : Forced w43 u20 := by
  have h : certBlock (w43.reverse) ks43 := by decide
  have e : ks43.map List.length = u20 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private def u44 : List ℕ := [0, 1, 0, 2, 0, 1, 0, 4]

private def ks44 : List (List ℕ) := [[], [1], [], [1, 2], [], [1], [], [1, 2, 4, 799]]

private def w45 := w44 ++ u44

private theorem fv44 : Forced w44 u44 := by
  have h : certBlock (w44.reverse) ks44 := by decide
  have e : ks44.map List.length = u44 := by decide
  simpa only [e,List.reverse_reverse] using block_sound h

private theorem last44 : Forced w44 u44 := fv44

private def end43 := u20 ++ u44

private theorem last43 : Forced w43 end43 := force_cat.mpr ⟨fv43,last44⟩

private def end42 := u19 ++ end43

private theorem last42 : Forced w42 end42 := force_cat.mpr ⟨fv42,last43⟩

private def end41 := u18 ++ end42

private theorem last41 : Forced w41 end41 := force_cat.mpr ⟨fv41,last42⟩

private def end40 := u17 ++ end41

private theorem last40 : Forced w40 end40 := force_cat.mpr ⟨fv40,last41⟩

private def end39 := u16 ++ end40

private theorem last39 : Forced w39 end39 := force_cat.mpr ⟨fv39,last40⟩

private def end38 := u15 ++ end39

private theorem last38 : Forced w38 end38 := force_cat.mpr ⟨fv38,last39⟩

private def end37 := u14 ++ end38

private theorem last37 : Forced w37 end37 := force_cat.mpr ⟨fv37,last38⟩

private def end36 := u13 ++ end37

private theorem last36 : Forced w36 end36 := force_cat.mpr ⟨fv36,last37⟩

private def end35 := u12 ++ end36

private theorem last35 : Forced w35 end35 := force_cat.mpr ⟨fv35,last36⟩

private def end34 := u11 ++ end35

private theorem last34 : Forced w34 end34 := force_cat.mpr ⟨fv34,last35⟩

private def end33 := u10 ++ end34

private theorem last33 : Forced w33 end33 := force_cat.mpr ⟨fv33,last34⟩

private def end32 := u9 ++ end33

private theorem last32 : Forced w32 end32 := force_cat.mpr ⟨fv32,last33⟩

private def end31 := u8 ++ end32

private theorem last31 : Forced w31 end31 := force_cat.mpr ⟨fv31,last32⟩

private def end30 := u7 ++ end31

private theorem last30 : Forced w30 end30 := force_cat.mpr ⟨fv30,last31⟩

private def end29 := u6 ++ end30

private theorem last29 : Forced w29 end29 := force_cat.mpr ⟨fv29,last30⟩

private def end28 := u5 ++ end29

private theorem last28 : Forced w28 end28 := force_cat.mpr ⟨fv28,last29⟩

private def end27 := u4 ++ end28

private theorem last27 : Forced w27 end27 := force_cat.mpr ⟨fv27,last28⟩

private def end26 := u3 ++ end27

private theorem last26 : Forced w26 end26 := force_cat.mpr ⟨fv26,last27⟩

private def end25 := u2 ++ end26

private theorem last25 : Forced w25 end25 := force_cat.mpr ⟨fv25,last26⟩

private def end24 := u1 ++ end25

private theorem last24 : Forced w24 end24 := force_cat.mpr ⟨fv24,last25⟩

private def end23 := u0 ++ end24

private theorem last23 : Forced w23 end23 := force_cat.mpr ⟨fv23,last24⟩

private def end22 := u22 ++ end23

private theorem last22 : Forced w22 end22 := force_cat.mpr ⟨fv22,last23⟩

private def end21 := u21 ++ end22

private theorem last21 : Forced w21 end21 := force_cat.mpr ⟨fv21,last22⟩

private def end20 := u20 ++ end21

private theorem last20 : Forced w20 end20 := force_cat.mpr ⟨fv20,last21⟩

private def end19 := u19 ++ end20

private theorem last19 : Forced w19 end19 := force_cat.mpr ⟨fv19,last20⟩

private def end18 := u18 ++ end19

private theorem last18 : Forced w18 end18 := force_cat.mpr ⟨fv18,last19⟩

private def end17 := u17 ++ end18

private theorem last17 : Forced w17 end17 := force_cat.mpr ⟨fv17,last18⟩

private def end16 := u16 ++ end17

private theorem last16 : Forced w16 end16 := force_cat.mpr ⟨fv16,last17⟩

private def end15 := u15 ++ end16

private theorem last15 : Forced w15 end15 := force_cat.mpr ⟨fv15,last16⟩

private def end14 := u14 ++ end15

private theorem last14 : Forced w14 end14 := force_cat.mpr ⟨fv14,last15⟩

private def end13 := u13 ++ end14

private theorem last13 : Forced w13 end13 := force_cat.mpr ⟨fv13,last14⟩

private def end12 := u12 ++ end13

private theorem last12 : Forced w12 end12 := force_cat.mpr ⟨fv12,last13⟩

private def end11 := u11 ++ end12

private theorem last11 : Forced w11 end11 := force_cat.mpr ⟨fv11,last12⟩

private def end10 := u10 ++ end11

private theorem last10 : Forced w10 end10 := force_cat.mpr ⟨fv10,last11⟩

private def end9 := u9 ++ end10

private theorem last9 : Forced w9 end9 := force_cat.mpr ⟨fv9,last10⟩

private def end8 := u8 ++ end9

private theorem last8 : Forced w8 end8 := force_cat.mpr ⟨fv8,last9⟩

private def end7 := u7 ++ end8

private theorem last7 : Forced w7 end7 := force_cat.mpr ⟨fv7,last8⟩

private def end6 := u6 ++ end7

private theorem last6 : Forced w6 end6 := force_cat.mpr ⟨fv6,last7⟩

private def end5 := u5 ++ end6

private theorem last5 : Forced w5 end5 := force_cat.mpr ⟨fv5,last6⟩

private def end4 := u4 ++ end5

private theorem last4 : Forced w4 end4 := force_cat.mpr ⟨fv4,last5⟩

private def end3 := u3 ++ end4

private theorem last3 : Forced w3 end3 := force_cat.mpr ⟨fv3,last4⟩

private def end2 := u2 ++ end3

private theorem last2 : Forced w2 end2 := force_cat.mpr ⟨fv2,last3⟩

private def end1 := u1 ++ end2

private theorem last1 : Forced w1 end1 := force_cat.mpr ⟨fv1,last2⟩

private def end0 := u0 ++ end1

private theorem last0 : Forced w0 end0 := force_cat.mpr ⟨fv0,last1⟩

private def actualD := (u0 ++ u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6 ++ u7 ++ u8 ++ u9 ++ u10 ++ u11 ++ u12 ++ u13 ++ u14 ++ u15 ++ u16 ++ u17 ++ u18 ++ u19)

private theorem fit43 : liftLast (positiveCode (actualD ++ [2,0,1,0,3]) 0) = end0 := by
  unfold positiveCode
  rw [lift_cat _ _ (by simp [ruler_ne]),lift_cat _ _ (ruler_ne _)]
  simp only [actualD,List.append_assoc,end0,end1,end2,end3,end4,end5,end6,end7,end8,end9,end10,end11,end12,end13,end14,end15,end16,end17,end18,end19,end20,end21,end22,end23,end24,end25,end26,end27,end28,end29,end30,end31,end32,end33,end34,end35,end36,end37,end38,end39,end40,end41,end42,end43]
  rfl

private theorem real43 (n : ℕ) : Forced center (liftLast (big (actualD++[2,0,1,0,3]) n)) := by
  apply lemma43_ind; unfold big; rw [lift_pairs,fit43]; exact force_pairs (p := w0) last0

private theorem forced45 (n : ℕ) : let b := actualD++[2,0,1,0,3]; let p := liftLast (big b n); Forced p (ruler (n+5) ++ center ++ (p ++ ruler (n+5))) := by
  dsimp only
  let b := actualD ++ [2,0,1,0,3]
  let p := liftLast (big b n)
  let r := ruler (n+5)
  change Forced p ((r ++ center) ++ (p ++ r))
  have hr : ∀ u, Forced u r := fun u => by simpa using force_pad (force_ruler (n+5)) u
  have hc : Forced (p++r) center := lemma42 actualD n
  have hp : Forced ((p++r)++center) p := force_pad (real43 n) (p++r)
  exact force_cat.mpr ⟨force_cat.mpr ⟨hr _,hc⟩, by rw [← List.append_assoc]; exact force_cat.mpr ⟨hp,hr _⟩⟩

private def frontD := c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++ c14 ++ c15 ++ c16 ++ c17 ++ c18 ++ c19 ++ c20 ++ c21 ++ c22 ++ c23 ++ c24

private theorem bd37 : baseD = frontD ++ [1,2,0,1,0,3] := by simp only [baseD,frontD,List.append_assoc];rfl

private theorem allRaised37 (n : ℕ) : NoSq (center ++ liftLast (big baseD n)) := by
  induction n with
  | zero => exact actualBase37
  | succ n ih =>
    rw [bd37] at ih ⊢;apply induction37 _ _ _ ih; intro x hx;have h : (frontD ++ [1,2,0,1,0,3]).all (· ≤ 3) := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h x hx)

private theorem everyLeft (n : ℕ) : NoSq (Z ++ big B (2+n)) := by
 apply concreteLeft39 _ n
 have e : B = baseD := by rfl
 rw [e];exact allRaised37
#print axioms everyLeft
end OMA.S_oeis_a356677
