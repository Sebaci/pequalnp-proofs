import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96267__k9

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def T : Nat := 22695876830976346085209568577817367903
private def f (x : Fin 7 → Bool) : Bool := T.testBit (tableIndex x)

private def witC : Circuit :=
  ⟨[⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [2, 7]⟩,
    ⟨GateOp.or, [3, 8]⟩,
    ⟨GateOp.and, [6, 8]⟩,
    ⟨GateOp.or, [5, 10]⟩,
    ⟨GateOp.and, [1, 11]⟩,
    ⟨GateOp.or, [0, 12]⟩,
    ⟨GateOp.and, [9, 13]⟩,
    ⟨GateOp.not, [14]⟩], 15⟩

private lemma witC_fanIn : FanInTwo witC := by
  intro g hg
  simp only [witC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

private lemma witC_size : witC.size ≤ 9 := by decide

private lemma vec7 (x : Fin 7 → Bool) : x = ![x 0, x 1, x 2, x 3, x 4, x 5, x 6] := by
  funext i; fin_cases i <;> rfl

private lemma witC_eval_bits :
    ∀ a0 a1 a2 a3 a4 a5 a6 : Bool,
      witC.eval (List.ofFn ![a0, a1, a2, a3, a4, a5, a6]) = f ![a0, a1, a2, a3, a4, a5, a6] := by
  decide

private lemma witC_eval : ∀ x : Fin 7 → Bool, witC.eval (List.ofFn x) = f x := by
  intro x
  rw [vec7 x]
  exact witC_eval_bits (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private def gateDep (L : List (Finset (Fin 7))) (g : Gate) : Finset (Fin 7) :=
  match g.op, g.inputs with
  | GateOp.not, a :: _ => L.getD a ∅
  | GateOp.not, [] => ∅
  | GateOp.and, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.and, [a] => L.getD a ∅
  | GateOp.or, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.or, [a] => L.getD a ∅
  | _, _ => ∅

private def depWires (gs : List Gate) (L : List (Finset (Fin 7))) : List (Finset (Fin 7)) :=
  gs.foldl (fun acc g => acc ++ [gateDep acc g]) L

private def initDep : List (Finset (Fin 7)) := List.ofFn fun i : Fin 7 => {i}

private def isBin (g : Gate) : Bool :=
  match g.op, g.inputs with
  | GateOp.and, [_, _] => true
  | GateOp.or, [_, _] => true
  | _, _ => false

private def isNot (g : Gate) : Bool :=
  match g.op with
  | GateOp.not => true
  | _ => false

private def isOk (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

private def countBin : List Gate → Nat
  | [] => 0
  | g :: gs => (if isBin g then 1 else 0) + countBin gs

private def countNot : List Gate → Nat
  | [] => 0
  | g :: gs => (if isNot g then 1 else 0) + countNot gs

private lemma countBin_add_countNot (gs : List Gate) :
    countBin gs + countNot gs ≤ gs.length := by
  induction gs with
  | nil => simp [countBin, countNot]
  | cons g gs ih =>
    simp only [countBin, countNot, List.length_cons]
    have hdisj : ¬ (isBin g = true ∧ isNot g = true) := by
      rcases g with ⟨op, ins⟩
      cases op <;> simp [isBin, isNot]
    cases hb : isBin g <;> cases hn : isNot g <;> simp_all <;> omega

private lemma getD_snoc {α : Type _} (L : List α) (v d : α) (j : Nat) :
    (L ++ [v]).getD j d = if j < L.length then L.getD j d else if j = L.length then v else d := by
  by_cases h1 : j < L.length
  · rw [if_pos h1, List.getD_eq_getElem?_getD, List.getElem?_append_left h1, ← List.getD_eq_getElem?_getD]
  · rw [if_neg h1]
    by_cases h2 : j = L.length
    · subst h2; simp
    · rw [if_neg h2, List.getD_eq_default]
      simp; omega

private lemma getD_ofFn_lt {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : j < n) :
    (List.ofFn fn).getD j d = fn ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hj, Option.getD_some]

private lemma getD_ofFn_ge {α : Type _} {n : Nat} (fn : Fin n → α) (d : α) {j : Nat} (hj : n ≤ j) :
    (List.ofFn fn).getD j d = d := by
  rw [List.getD_eq_default]; simp [hj]

private def MonotoneOn (S : Finset (Fin 7)) (p : Fin 7 → Bool) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool,
    (∀ i ∈ S, x i = p i → y i = p i) → u x = true → u y = true

private def DepOnly (S : Finset (Fin 7)) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool, (∀ i ∈ S, x i = y i) → u x = u y

private def ROInter (S : Finset (Fin 7)) (p : Fin 7 → Bool) (u : (Fin 7 → Bool) → Bool) : Prop :=
  ∀ x y : Fin 7 → Bool,
    u x = true → u y = false →
    (∀ i ∈ S, x i = p i → u (Function.update x i (!p i)) = false) →
    (∀ i ∈ S, y i ≠ p i → u (Function.update y i (p i)) = true) →
    (S.filter fun i => x i = p i ∧ y i ≠ p i).card ≤ 1

private def UnateRO (S : Finset (Fin 7)) (u : (Fin 7 → Bool) → Bool) : Prop :=
  DepOnly S u ∧ ∃ p : Fin 7 → Bool, MonotoneOn S p u ∧ ROInter S p u

private lemma unateRO_const (b : Bool) : UnateRO ∅ (fun _ => b) := by
  refine ⟨fun _ _ _ => rfl, fun _ => true, fun _ _ _ h => h, ?_⟩
  intro _ _ _ _ _ _; simp

private lemma unateRO_var (k : Fin 7) : UnateRO {k} (fun x => x k) := by
  refine ⟨fun x y h => h k (by simp), fun _ => true, ?_, ?_⟩
  · intro x y h hx; exact h k (by simp) hx
  · intro _ _ _ _ _ _
    exact (Finset.card_filter_le _ _).trans (by simp)

private lemma bool_ne_eq_not (a b : Bool) : a ≠ b ↔ a = !b := by
  cases a <;> cases b <;> decide

private lemma unateRO_not {S : Finset (Fin 7)} {u : (Fin 7 → Bool) → Bool} (h : UnateRO S u) :
    UnateRO S (fun x => !(u x)) := by
  obtain ⟨hdep, p, hmon, hro⟩ := h
  refine ⟨fun x y hxy => by dsimp only; rw [hdep x y hxy], fun i => !(p i), ?_, ?_⟩
  · intro x y hxy hx
    dsimp only at hxy hx ⊢
    have hux : u x = false := by cases h1 : u x <;> simp_all
    cases huy : u y
    · rfl
    · exfalso
      have hdom : ∀ i ∈ S, y i = p i → x i = p i := by
        intro i hi hyi
        by_contra hxi
        have h1 : x i = !p i := (bool_ne_eq_not _ _).mp hxi
        have h2 : y i = !p i := hxy i hi h1
        rw [hyi] at h2
        cases p i <;> simp at h2
      have := hmon y x hdom huy
      rw [this] at hux; cases hux
  · intro x y hnx hny hmin hmax
    dsimp only at hnx hny hmin hmax ⊢
    have hux : u x = false := by cases h1 : u x <;> simp_all
    have huy : u y = true := by cases h1 : u y <;> simp_all
    have hmin' : ∀ i ∈ S, y i = p i → u (Function.update y i (!p i)) = false := by
      intro i hi hyi
      have h1 : y i ≠ !p i := by rw [hyi]; cases p i <;> decide
      have h2 := hmax i hi h1
      cases h3 : u (Function.update y i (!p i)) <;> simp_all
    have hmax' : ∀ i ∈ S, x i ≠ p i → u (Function.update x i (p i)) = true := by
      intro i hi hxi
      have h1 : x i = !p i := (bool_ne_eq_not _ _).mp hxi
      have h2 := hmin i hi h1
      rw [Bool.not_not] at h2
      cases h3 : u (Function.update x i (p i)) <;> simp_all
    have hcard := hro y x huy hux hmin' hmax'
    have hfeq : (S.filter fun i => x i = !p i ∧ y i ≠ !p i) =
        (S.filter fun i => y i = p i ∧ x i ≠ p i) := by
      ext i; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hi, h1, h2⟩
        exact ⟨hi, by cases hy : y i <;> cases hp : p i <;> simp_all, by rw [h1]; cases p i <;> decide⟩
      · rintro ⟨hi, h1, h2⟩
        exact ⟨hi, (bool_ne_eq_not _ _).mp h2, by rw [h1]; cases p i <;> decide⟩
    rw [hfeq]; exact hcard

private lemma roInter_and_side {A B : Finset (Fin 7)} {v1 v2 : (Fin 7 → Bool) → Bool}
    {p q1 q2 : Fin 7 → Bool} {x y : Fin 7 → Bool}
    (hAB : Disjoint A B) (hd1 : DepOnly A v1) (hd2 : DepOnly B v2)
    (hr1 : ROInter A q1 v1) (hp1 : ∀ i ∈ A, p i = q1 i)
    (hx1 : v1 x = true) (hx2 : v2 x = true) (hy1 : v1 y = false)
    (hmin : ∀ i ∈ A ∪ B, x i = p i → (v1 (Function.update x i (!p i)) && v2 (Function.update x i (!p i))) = false)
    (hmax : ∀ i ∈ A ∪ B, y i ≠ p i → (v1 (Function.update y i (p i)) && v2 (Function.update y i (p i))) = true) :
    ((A ∪ B).filter fun i => x i = p i ∧ y i ≠ p i).card ≤ 1 := by
  have hallB : ∀ j ∈ B, y j = p j := by
    intro j hj
    by_contra hnj
    have hupd := hmax j (Finset.mem_union_right _ hj) hnj
    have hv1u : v1 (Function.update y j (p j)) = v1 y :=
      hd1 _ _ fun i hi => Function.update_of_ne (fun h => by subst h; exact Finset.disjoint_left.mp hAB hi hj) _ _
    rw [hv1u, hy1] at hupd; simp at hupd
  have hmin1 : ∀ i ∈ A, x i = q1 i → v1 (Function.update x i (!q1 i)) = false := by
    intro i hi hxi
    have h1 : x i = p i := by rw [hp1 i hi]; exact hxi
    have hupd := hmin i (Finset.mem_union_left _ hi) h1
    rw [hp1 i hi] at hupd
    have hv2u : v2 (Function.update x i (!q1 i)) = v2 x :=
      hd2 _ _ fun j hj => Function.update_of_ne (fun h => by subst h; exact Finset.disjoint_left.mp hAB hi hj) _ _
    rw [hv2u, hx2, Bool.and_true] at hupd
    exact hupd
  have hmax1 : ∀ i ∈ A, y i ≠ q1 i → v1 (Function.update y i (q1 i)) = true := by
    intro i hi hyi
    have h1 : y i ≠ p i := by rw [hp1 i hi]; exact hyi
    have hupd := hmax i (Finset.mem_union_left _ hi) h1
    rw [hp1 i hi] at hupd
    exact (Bool.and_eq_true _ _).mp hupd |>.1
  have hcard := hr1 x y hx1 hy1 hmin1 hmax1
  have hfeq : ((A ∪ B).filter fun i => x i = p i ∧ y i ≠ p i) =
      (A.filter fun i => x i = q1 i ∧ y i ≠ q1 i) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_union]; constructor
    · rintro ⟨ha | hb, h1, h2⟩
      · exact ⟨ha, by rw [← hp1 i ha]; exact h1, by rw [← hp1 i ha]; exact h2⟩
      · exact absurd (hallB i hb) h2
    · rintro ⟨ha, h1, h2⟩
      exact ⟨Or.inl ha, by rw [hp1 i ha]; exact h1, by rw [hp1 i ha]; exact h2⟩
  rw [hfeq]; exact hcard

private lemma unateRO_and {S1 S2 : Finset (Fin 7)} {u1 u2 : (Fin 7 → Bool) → Bool}
    (hdisj : Disjoint S1 S2) (h1 : UnateRO S1 u1) (h2 : UnateRO S2 u2) :
    UnateRO (S1 ∪ S2) (fun x => u1 x && u2 x) := by
  obtain ⟨hd1, p1, hm1, hr1⟩ := h1
  obtain ⟨hd2, p2, hm2, hr2⟩ := h2
  let p : Fin 7 → Bool := fun i => if i ∈ S1 then p1 i else p2 i
  have hp1 : ∀ i ∈ S1, p i = p1 i := fun i hi => if_pos hi
  have hp2 : ∀ i ∈ S2, p i = p2 i := fun i hi => if_neg (Finset.disjoint_right.mp hdisj hi)
  refine ⟨fun x y hxy => by
    dsimp only
    rw [hd1 x y (fun i hi => hxy i (Finset.mem_union_left _ hi)),
        hd2 x y (fun i hi => hxy i (Finset.mem_union_right _ hi))], p, ?_, ?_⟩
  · intro x y hxy hux
    dsimp only at hux ⊢
    have hx1 : u1 x = true := (Bool.and_eq_true _ _).mp hux |>.1
    have hx2 : u2 x = true := (Bool.and_eq_true _ _).mp hux |>.2
    have hy1 : u1 y = true := hm1 x y (fun i hi h => by
      have := hxy i (Finset.mem_union_left _ hi) (by rw [hp1 i hi]; exact h)
      rwa [hp1 i hi] at this) hx1
    have hy2 : u2 y = true := hm2 x y (fun i hi h => by
      have := hxy i (Finset.mem_union_right _ hi) (by rw [hp2 i hi]; exact h)
      rwa [hp2 i hi] at this) hx2
    simp [hy1, hy2]
  · intro x y hx hy hmin hmax
    dsimp only at hx hy hmin hmax
    have hx1 : u1 x = true := (Bool.and_eq_true _ _).mp hx |>.1
    have hx2 : u2 x = true := (Bool.and_eq_true _ _).mp hx |>.2
    cases hy1 : u1 y
    · exact roInter_and_side (q2 := p2) hdisj hd1 hd2 hr1 hp1 hx1 hx2 hy1 hmin hmax
    · have hy2 : u2 y = false := by rw [hy1, Bool.true_and] at hy; exact hy
      rw [Finset.union_comm]
      exact roInter_and_side (q2 := p1) hdisj.symm hd2 hd1 hr2 hp2 hx2 hx1 hy2
        (fun i hi h => by
          have := hmin i (by rwa [Finset.union_comm]) h
          rwa [Bool.and_comm])
        (fun i hi h => by
          have := hmax i (by rwa [Finset.union_comm]) h
          rwa [Bool.and_comm])

private lemma unateRO_or {S1 S2 : Finset (Fin 7)} {u1 u2 : (Fin 7 → Bool) → Bool}
    (hdisj : Disjoint S1 S2) (h1 : UnateRO S1 u1) (h2 : UnateRO S2 u2) :
    UnateRO (S1 ∪ S2) (fun x => u1 x || u2 x) := by
  have h := unateRO_not (unateRO_and hdisj (unateRO_not h1) (unateRO_not h2))
  have heq : (fun x => !(!u1 x && !u2 x)) = (fun x => u1 x || u2 x) := by
    funext x; cases u1 x <;> cases u2 x <;> rfl
  rwa [heq] at h

private lemma eval_gateDep_depOnly (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (W : (Fin 7 → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      (∀ j, DepOnly (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, DepOnly ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ hD j; exact hD j
  | cons g gs ih =>
    intro L W hlen hok hD
    have hg : isOk g := hok g (by simp)
    have hgs : ∀ g' ∈ gs, isOk g' := fun g' hg' => hok g' (by simp [hg'])
    apply ih (L ++ [gateDep L g]) (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · intro x; simp [hlen x]
    · exact hgs
    · intro j x y hxy
      dsimp only
      rw [getD_snoc, getD_snoc, hlen x, hlen y]
      by_cases hj1 : j < L.length
      · rw [if_pos hj1, if_pos hj1]
        rw [getD_snoc, if_pos hj1] at hxy
        exact hD j x y hxy
      · rw [if_neg hj1, if_neg hj1]
        by_cases hj2 : j = L.length
        · rw [if_pos hj2, if_pos hj2]
          rw [getD_snoc, if_neg hj1, if_pos hj2] at hxy
          rcases hg with ⟨hop, hlenG⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl <;>
            rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y (fun i hi => hxy i (Finset.mem_union_left _ hi))
            have hb := hD b x y (fun i hi => hxy i (Finset.mem_union_right _ hi))
            simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
          · simp at hlenG
          · rfl
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp only [gateDep] at hxy
            have ha := hD a x y hxy
            simp [GateOp.eval] at ha ⊢; exact ha
          · simp at hlenG
        · rw [if_neg hj2, if_neg hj2]

private lemma noNot_monotone (gs : List Gate) :
    ∀ (W : (Fin 7 → Bool) → List Bool),
      (∀ g ∈ gs, isOk g ∧ isNot g = false) →
      (∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        (W x).length = (W y).length ∧ ∀ j, (W x).getD j false = true → (W y).getD j false = true) →
      ∀ x y : Fin 7 → Bool, (∀ i, x i = true → y i = true) →
        ∀ j, (evalWires gs (W x)).getD j false = true → (evalWires gs (W y)).getD j false = true := by
  induction gs with
  | nil => intro W _ hM x y hxy j h; exact (hM x y hxy).2 j h
  | cons g gs ih =>
    intro W hok hM
    have hg := hok g (by simp)
    apply ih (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · exact fun g' hg' => hok g' (by simp [hg'])
    · intro x y hxy
      obtain ⟨hl, hm⟩ := hM x y hxy
      refine ⟨by simp [hl], ?_⟩
      intro j hj
      rw [getD_snoc] at hj ⊢
      rw [hl] at hj
      by_cases h1 : j < (W y).length
      · rw [if_pos h1] at hj ⊢; exact hm j hj
      · rw [if_neg h1] at hj ⊢
        by_cases h2 : j = (W y).length
        · rw [if_pos h2] at hj ⊢
          rcases hg with ⟨⟨hop, _⟩, hnn⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl
          · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq, forall_exists_index,
              and_imp, forall_apply_eq_imp_iff₂] at hj ⊢
            intro a ha; exact hm a (hj a ha)
          · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq] at hj ⊢
            obtain ⟨_, ⟨a, ha, rfl⟩, hval⟩ := hj
            exact ⟨_, ⟨a, ha, rfl⟩, hm a hval⟩
          · simp [isNot] at hnn
        · rw [if_neg h2] at hj; cases hj

private def GoodCol (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7) : Prop :=
  ∀ j, ∀ u ∈ L.getD j ∅, ∀ v ∈ L.getD j ∅, col u = col v

private def DisjRun : List Gate → List (Finset (Fin 7)) → Prop
  | [], _ => True
  | g :: gs, L =>
      (match g.op, g.inputs with
       | GateOp.and, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
       | GateOp.or, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
       | _, _ => True) ∧ DisjRun gs (L ++ [gateDep L g])

private lemma recolor_card (col : Fin 7 → Fin 7) (ca cb : Fin 7) :
    (Finset.univ.image col).card ≤
      (Finset.univ.image (fun i => if col i = cb then ca else col i)).card + 1 := by
  let col' : Fin 7 → Fin 7 := fun i => if col i = cb then ca else col i
  have hsub : Finset.univ.image col ⊆ insert cb (Finset.univ.image col') := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases h : col i = cb
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [col', h]⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma goodCol_snoc {L : List (Finset (Fin 7))} {S : Finset (Fin 7)} {col : Fin 7 → Fin 7}
    (hL : GoodCol L col) (hS : ∀ u ∈ S, ∀ v ∈ S, col u = col v) :
    GoodCol (L ++ [S]) col := by
  intro j u hu v hv
  rw [getD_snoc] at hu hv
  by_cases h1 : j < L.length
  · rw [if_pos h1] at hu hv; exact hL j u hu v hv
  · rw [if_neg h1] at hu hv
    by_cases h2 : j = L.length
    · rw [if_pos h2] at hu hv; exact hS u hu v hv
    · rw [if_neg h2] at hu; simp at hu

private lemma goodCol_step_same {L : List (Finset (Fin 7))} {col : Fin 7 → Fin 7} {g : Gate}
    (hL : GoodCol L col) (hb : isBin g = false) : GoodCol (L ++ [gateDep L g]) col := by
  apply goodCol_snoc hL
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, gateDep] at hb ⊢
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a

private lemma coloring_bound (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (col : Fin 7 → Fin 7),
      GoodCol L col →
      ∃ col' : Fin 7 → Fin 7,
        GoodCol (depWires gs L) col' ∧
        (Finset.univ.image col).card ≤ (Finset.univ.image col').card + countBin gs ∧
        (¬ DisjRun gs L → (Finset.univ.image col).card + 1 ≤ (Finset.univ.image col').card + countBin gs) := by
  induction gs with
  | nil =>
    intro L col hL
    exact ⟨col, hL, by simp [countBin], fun h => absurd trivial h⟩
  | cons g gs ih =>
    intro L col hL
    cases hbin : isBin g
    · have hgood1 := goodCol_step_same hL hbin
      obtain ⟨col', hgc', hbd', hnd'⟩ := ih _ col hgood1
      refine ⟨col', hgc', ?_, ?_⟩
      · simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hbd'
      · intro hnd
        have hndTail : ¬ DisjRun gs (L ++ [gateDep L g]) := by
          intro ht; apply hnd
          rcases g with ⟨op, ins⟩
          cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin <;> exact ⟨trivial, ht⟩
        simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact hnd' hndTail
    · rcases g with ⟨op, ins⟩
      have hcases : (op = GateOp.and ∨ op = GateOp.or) ∧ ∃ a b, ins = [a, b] := by
        cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin ⊢
      obtain ⟨hop, a, b, rfl⟩ := hcases
      have hdep_eq : gateDep L ⟨op, [a, b]⟩ = L.getD a ∅ ∪ L.getD b ∅ := by
        rcases hop with rfl | rfl <;> rfl
      by_cases hdisj : Disjoint (L.getD a ∅) (L.getD b ∅)
      · by_cases hneA : (L.getD a ∅).Nonempty
        · by_cases hneB : (L.getD b ∅).Nonempty
          · obtain ⟨ua, hua⟩ := hneA
            obtain ⟨ub, hub⟩ := hneB
            let col1 : Fin 7 → Fin 7 := fun i => if col i = col ub then col ua else col i
            have hL1 : GoodCol L col1 := by
              intro j u hu v hv; simp [col1, hL j u hu v hv]
            have hU1 : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, ∀ v ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col1 v := by
              have hval : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, col1 u = col ua := by
                intro u hu
                rcases Finset.mem_union.mp hu with ha | hb
                · have := hL a u ha ua hua; simp [col1, this]
                · have := hL b u hb ub hub; simp [col1, this]
              intro u hu v hv; rw [hval u hu, hval v hv]
            have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col1 := by
              rw [hdep_eq]; exact goodCol_snoc hL1 hU1
            obtain ⟨col', hgc', hbd', hnd'⟩ := ih _ col1 hgood1
            have hrc : (Finset.univ.image col).card ≤ (Finset.univ.image col1).card + 1 :=
              recolor_card col (col ua) (col ub)
            refine ⟨col', hgc', ?_, ?_⟩
            · simp only [countBin, hbin, ↓reduceIte]; omega
            · intro hnd
              have hndTail : ¬ DisjRun gs (L ++ [gateDep L ⟨op, [a, b]⟩]) := by
                intro ht; apply hnd; rcases hop with rfl | rfl <;> exact ⟨hdisj, ht⟩
              have := hnd' hndTail
              simp only [countBin, hbin, ↓reduceIte]; omega
          · have hemB : L.getD b ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneB
            have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
              rw [hdep_eq, hemB, Finset.union_empty]; exact goodCol_snoc hL (hL a)
            obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
            refine ⟨col', hgc', ?_, ?_⟩
            · simp only [countBin, hbin, ↓reduceIte]; omega
            · intro _; simp only [countBin, hbin, ↓reduceIte]; omega
        · have hemA : L.getD a ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
          have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
            rw [hdep_eq, hemA, Finset.empty_union]; exact goodCol_snoc hL (hL b)
          obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
          refine ⟨col', hgc', ?_, ?_⟩
          · simp only [countBin, hbin, ↓reduceIte]; omega
          · intro _; simp only [countBin, hbin, ↓reduceIte]; omega
      · obtain ⟨w, hwa, hwb⟩ := Finset.not_disjoint_iff.mp hdisj
        have hU : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, ∀ v ∈ L.getD a ∅ ∪ L.getD b ∅, col u = col v := by
          have hval : ∀ u ∈ L.getD a ∅ ∪ L.getD b ∅, col u = col w := by
            intro u hu
            rcases Finset.mem_union.mp hu with ha | hb
            · exact hL a u ha w hwa
            · exact hL b u hb w hwb
          intro u hu v hv; rw [hval u hu, hval v hv]
        have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
          rw [hdep_eq]; exact goodCol_snoc hL hU
        obtain ⟨col', hgc', hbd', _⟩ := ih _ col hgood1
        refine ⟨col', hgc', ?_, ?_⟩
        · simp only [countBin, hbin, ↓reduceIte]; omega
        · intro _; simp only [countBin, hbin, ↓reduceIte]; omega

private lemma disjRun_unateRO (gs : List Gate) :
    ∀ (L : List (Finset (Fin 7))) (W : (Fin 7 → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      DisjRun gs L →
      (∀ j, UnateRO (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, UnateRO ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ _ hU j; exact hU j
  | cons g gs ih =>
    intro L W hlen hok hdisj hU
    have hg : isOk g := hok g (by simp)
    apply ih (L ++ [gateDep L g]) (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
    · intro x; simp [hlen x]
    · exact fun g' hg' => hok g' (by simp [hg'])
    · exact hdisj.2
    · intro j
      have heqL : (L ++ [gateDep L g]).getD j ∅ =
          if j < L.length then L.getD j ∅ else if j = L.length then gateDep L g else ∅ := getD_snoc L _ ∅ j
      have heqW : (fun x => (W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)]).getD j false) =
          if j < L.length then (fun x => (W x).getD j false)
          else if j = L.length then (fun x => g.op.eval (g.inputs.map fun i => (W x).getD i false))
          else (fun _ => false) := by
        funext x; rw [getD_snoc, hlen x]; split_ifs <;> rfl
      rw [heqL, heqW]
      by_cases h1 : j < L.length
      · rw [if_pos h1, if_pos h1]; exact hU j
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : j = L.length
        · rw [if_pos h2, if_pos h2]
          rcases hg with ⟨hop, hlenG⟩
          rcases g with ⟨op, ins⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
          rcases hop with rfl | rfl | rfl <;>
            rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
          · exact unateRO_const true
          · simpa [gateDep, GateOp.eval] using hU a
          · simpa [gateDep, GateOp.eval] using unateRO_and hdisj.1 (hU a) (hU b)
          · simp at hlenG
          · exact unateRO_const false
          · simpa [gateDep, GateOp.eval] using hU a
          · simpa [gateDep, GateOp.eval] using unateRO_or hdisj.1 (hU a) (hU b)
          · simp at hlenG
          · exact unateRO_const true
          · simpa [gateDep, GateOp.eval] using unateRO_not (hU a)
          · simpa [gateDep, GateOp.eval] using unateRO_not (hU a)
          · simp at hlenG
        · rw [if_neg h2, if_neg h2]; exact unateRO_const false

private def bits7 (m : Nat) : Fin 7 → Bool := fun i => Nat.testBit m i.val

private def negFlipRow : Fin 7 → Nat := ![4, 17, 1, 1, 3, 6, 6]

private lemma f_negFlip :
    ∀ i : Fin 7,
      bits7 (negFlipRow i) i = false ∧
      f (bits7 (negFlipRow i)) = true ∧
      f (Function.update (bits7 (negFlipRow i)) i true) = false := by
  decide

private def xWit : Fin 7 → Bool := fun i => !(Nat.testBit 53 i.val)
private def yWit : Fin 7 → Bool := fun i => Nat.testBit 5 i.val

private lemma wit_props :
    f xWit = true ∧ f yWit = false ∧
    (∀ i : Fin 7, xWit i = false → f (Function.update xWit i true) = false) ∧
    (∀ i : Fin 7, yWit i ≠ false → f (Function.update yWit i false) = true) ∧
    2 ≤ (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false).card := by
  decide

private lemma lower8 (t : Nat) (h : HasCircuitSize 7 f t) : 8 ≤ t := by
  by_contra hlt
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hC7 : C.gates.length ≤ 7 := by unfold Circuit.size at hsz; omega
  have hok : ∀ g ∈ C.gates, isOk g := hfan
  have hinitLen : ∀ x : Fin 7 → Bool, (List.ofFn x).length = initDep.length := by
    intro x; simp [initDep]
  have hinitU : ∀ j, UnateRO (initDep.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) := by
    intro j
    by_cases hj : j < 7
    · have h1 : initDep.getD j ∅ = {⟨j, hj⟩} := getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj
      have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j, hj⟩) := by
        funext x; exact getD_ofFn_lt x false hj
      rw [h1, h2]; exact unateRO_var ⟨j, hj⟩
    · have h1 : initDep.getD j ∅ = ∅ := getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (by omega)
      have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
        funext x; exact getD_ofFn_ge x false (by omega)
      rw [h1, h2]; exact unateRO_const false
  have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
    have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
      (fun j => (hinitU j).1) C.output
    have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
      funext x; exact hev x
    rwa [h2] at h1
  have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    by_contra hni
    obtain ⟨_, hf0, hf1⟩ := f_negFlip i
    have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
      (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
    rw [hf0, hf1] at heq; cases heq
  have hnotPos : 1 ≤ countNot C.gates := by
    by_contra h0
    have hallNN : ∀ g ∈ C.gates, isOk g ∧ isNot g = false := by
      have hcz : countNot C.gates = 0 := by omega
      have haux : ∀ gs : List Gate, countNot gs = 0 → ∀ g ∈ gs, isNot g = false := by
        intro gs hgs; induction gs with
        | nil => intro g hg; simp at hg
        | cons g0 gs ih =>
          simp only [countNot] at hgs
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · cases h : isNot g' <;> simp_all
          · exact ih (by cases isNot g0 <;> simp_all) g' hg'
      exact fun g hg => ⟨hok g hg, haux C.gates hcz g hg⟩
    obtain ⟨hx0, hfx, hfy⟩ := f_negFlip 0
    have hxy : ∀ i : Fin 7, bits7 (negFlipRow 0) i = true → Function.update (bits7 (negFlipRow 0)) 0 true i = true := by
      intro i hi
      by_cases h0i : i = 0
      · subst h0i; simp
      · rwa [Function.update_of_ne h0i]
    have hm := noNot_monotone C.gates (fun x => List.ofFn x) hallNN (fun a b hab => by
      refine ⟨by simp, fun j hj => ?_⟩
      by_cases hj7 : j < 7
      · rw [getD_ofFn_lt a false hj7] at hj
        rw [getD_ofFn_lt b false hj7]
        exact hab ⟨j, hj7⟩ hj
      · rw [getD_ofFn_ge a false (by omega)] at hj; cases hj) _ _ hxy C.output
    have hfx' : (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).getD C.output false = true := by
      change C.eval (List.ofFn (bits7 (negFlipRow 0))) = true; rw [hev]; exact hfx
    have hfy' : (evalWires C.gates (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true))).getD C.output false = true :=
      hm hfx'
    change C.eval (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true)) = true at hfy'
    rw [hev] at hfy'; rw [hfy'] at hfy; cases hfy
  have hbinLe : countBin C.gates ≤ 6 := by
    have := countBin_add_countNot C.gates; omega
  have hinitCol : GoodCol initDep id := by
    intro j u hu v hv
    unfold initDep at hu hv
    by_cases hj : j < 7
    · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
      simp only [Finset.mem_singleton] at hu hv
      rw [hu, hv]
    · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu
      simp at hu
  obtain ⟨col', hgc', hbd', hnd'⟩ := coloring_bound C.gates initDep id hinitCol
  have hcolCard1 : (Finset.univ.image col').card = 1 := by
    have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
      hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
    have himg : Finset.univ.image col' = {col' 0} := by
      ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩; exact hconst i
      · rintro rfl; exact ⟨0, rfl⟩
    rw [himg]; simp
  have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
  have hdisj : DisjRun C.gates initDep := by
    by_contra hnd
    have := hnd' hnd
    omega
  have hUout : UnateRO Finset.univ f := by
    have h1 := disjRun_unateRO C.gates initDep (fun x => List.ofFn x) hinitLen hok hdisj hinitU C.output
    have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
      funext x; exact hev x
    rw [houtUniv, h2] at h1; exact h1
  obtain ⟨_, p, hmon, hro⟩ := hUout
  have hpFalse : ∀ i : Fin 7, p i = false := by
    intro i
    cases hpi : p i
    · rfl
    · exfalso
      obtain ⟨hx0, hf0, hf1⟩ := f_negFlip i
      have hdom : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
          bits7 (negFlipRow i) j = p j → Function.update (bits7 (negFlipRow i)) i true j = p j := by
        intro j _ hj
        by_cases hji : j = i
        · subst hji; simp [hpi]
        · rwa [Function.update_of_ne hji]
      have := hmon (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true) hdom hf0
      rw [this] at hf1; cases hf1
  obtain ⟨hxW, hyW, hminW, hmaxW, hcardW⟩ := wit_props
  have hle1 := hro xWit yWit hxW hyW
    (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hminW i hi)
    (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hmaxW i hi)
  have hfeq : (Finset.univ.filter fun i : Fin 7 => xWit i = p i ∧ yWit i ≠ p i) =
      (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false) := by
    ext i; simp [hpFalse i]
  rw [hfeq] at hle1
  omega


private lemma unateRO_shrink {S E : Finset (Fin 7)} {u : (Fin 7 → Bool) → Bool}
    (hU : UnateRO S u) (hsub : E ⊆ S) (hdepE : DepOnly E u) : UnateRO E u := by
  obtain ⟨_, p, hmon, hro⟩ := hU
  refine ⟨hdepE, p, ?_, ?_⟩
  · intro x y hxy hx
    let y' : Fin 7 → Bool := fun i => if i ∈ E then y i else x i
    have hdom : ∀ i ∈ S, x i = p i → y' i = p i := by
      intro i _ hi
      by_cases hiE : i ∈ E
      · simp only [y', if_pos hiE]; exact hxy i hiE hi
      · simp only [y', if_neg hiE]; exact hi
    have hy' := hmon x y' hdom hx
    have heq : u y = u y' := hdepE y y' (fun i hi => by simp [y', hi])
    rw [heq]; exact hy'
  · intro x y hx hy hmin hmax
    let x' : Fin 7 → Bool := fun i => if i ∈ E then x i else !p i
    let y' : Fin 7 → Bool := fun i => if i ∈ E then y i else p i
    have hx' : u x' = true := by rw [← hdepE x x' (fun i hi => by simp [x', hi])]; exact hx
    have hy' : u y' = false := by rw [← hdepE y y' (fun i hi => by simp [y', hi])]; exact hy
    have hmin' : ∀ i ∈ S, x' i = p i → u (Function.update x' i (!p i)) = false := by
      intro i _ hi
      have hiE : i ∈ E := by
        by_contra hni
        simp only [x', if_neg hni] at hi
        cases hp : p i <;> simp_all
      have hxi : x i = p i := by simpa [x', hiE] using hi
      have heq : u (Function.update x' i (!p i)) = u (Function.update x i (!p i)) :=
        hdepE _ _ (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, x', hj])
      rw [heq]; exact hmin i hiE hxi
    have hmax' : ∀ i ∈ S, y' i ≠ p i → u (Function.update y' i (p i)) = true := by
      intro i _ hi
      have hiE : i ∈ E := by
        by_contra hni
        simp only [y', if_neg hni] at hi
        exact hi rfl
      have hyi : y i ≠ p i := by simpa [y', hiE] using hi
      have heq : u (Function.update y' i (p i)) = u (Function.update y i (p i)) :=
        hdepE _ _ (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp
          · simp [Function.update_of_ne hji, y', hj])
      rw [heq]; exact hmax i hiE hyi
    have hfeq : (E.filter fun i => x i = p i ∧ y i ≠ p i) =
        (S.filter fun i => x' i = p i ∧ y' i ≠ p i) := by
      ext i; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hiE, h1, h2⟩
        exact ⟨hsub hiE, by simpa [x', hiE] using h1, by simpa [y', hiE] using h2⟩
      · rintro ⟨_, h1, h2⟩
        have hiE : i ∈ E := by
          by_contra hni
          simp only [y', if_neg hni] at h2
          exact h2 rfl
        exact ⟨hiE, by simpa [x', hiE] using h1, by simpa [y', hiE] using h2⟩
    rw [hfeq]; exact hro x' y' hx' hy' hmin' hmax'

private def maskSet (m : Nat) : Finset (Fin 7) :=
  Finset.univ.filter fun i : Fin 7 => Nat.testBit m i.val

private lemma bits7_tableIndex (x : Fin 7 → Bool) : bits7 (tableIndex x) = x := by
  have h : ∀ a0 a1 a2 a3 a4 a5 a6 : Bool,
      bits7 (tableIndex ![a0, a1, a2, a3, a4, a5, a6]) = ![a0, a1, a2, a3, a4, a5, a6] := by
    decide
  rw [vec7 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private lemma tableIndex_lt (x : Fin 7 → Bool) : tableIndex x < 128 := by
  have h : ∀ a0 a1 a2 a3 a4 a5 a6 : Bool, tableIndex ![a0, a1, a2, a3, a4, a5, a6] < 128 := by
    decide
  rw [vec7 x]; exact h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)

private lemma depOnly_of_indep {E : Finset (Fin 7)} {u : (Fin 7 → Bool) → Bool}
    (hind : ∀ j : Fin 7, j ∉ E → ∀ x : Fin 7 → Bool, u x = u (Function.update x j (!x j))) :
    DepOnly E u := by
  have haux : ∀ k : Nat, k ≤ 7 → ∀ x y : Fin 7 → Bool,
      (∀ j : Fin 7, k ≤ j.val ∨ j ∈ E → x j = y j) → u x = u y := by
    intro k
    induction k with
    | zero =>
      intro _ x y hxy
      have : x = y := funext fun j => hxy j (Or.inl (Nat.zero_le _))
      rw [this]
    | succ k ih =>
      intro hk x y hxy
      let j0 : Fin 7 := ⟨k, by omega⟩
      by_cases hjE : j0 ∈ E
      · apply ih (by omega) x y
        intro j hj
        rcases hj with hge | hmem
        · by_cases hjk : j.val = k
          · have hjeq : j = j0 := Fin.ext hjk
            rw [hjeq]; exact hxy j0 (Or.inr hjE)
          · exact hxy j (Or.inl (by omega))
        · exact hxy j (Or.inr hmem)
      · by_cases hsame : x j0 = y j0
        · apply ih (by omega) x y
          intro j hj
          rcases hj with hge | hmem
          · by_cases hjk : j.val = k
            · have hjeq : j = j0 := Fin.ext hjk
              rw [hjeq]; exact hsame
            · exact hxy j (Or.inl (by omega))
          · exact hxy j (Or.inr hmem)
        · have hflip : Function.update x j0 (!x j0) j0 = y j0 := by
            simp only [Function.update_self]
            cases hx0 : x j0 <;> cases hy0 : y j0 <;> simp_all
          rw [hind j0 hjE x]
          apply ih (by omega) (Function.update x j0 (!x j0)) y
          intro j hj
          by_cases hjj0 : j = j0
          · subst hjj0; exact hflip
          · rw [Function.update_of_ne hjj0]
            rcases hj with hge | hmem
            · exact hxy j (Or.inl (by
                have : j.val ≠ k := fun h => hjj0 (Fin.ext h)
                omega))
            · exact hxy j (Or.inr hmem)
  intro x y hxy
  exact haux 7 (le_refl 7) x y (fun j hj => by
    rcases hj with hge | hmem
    · omega
    · exact hxy j hmem)

private def usedIns (g : Gate) : List Nat :=
  match g.op, g.inputs with
  | GateOp.and, [a, b] => [a, b]
  | GateOp.or, [a, b] => [a, b]
  | GateOp.not, a :: _ => [a]
  | _, _ => []

private def inBoundsReads : List Gate → Nat → List Nat
  | [], _ => []
  | g :: gs, base => (usedIns g).filter (· < base) ++ inBoundsReads gs (base + 1)

private lemma inBoundsReads_append (gs1 gs2 : List Gate) (base : Nat) :
    inBoundsReads (gs1 ++ gs2) base = inBoundsReads gs1 base ++ inBoundsReads gs2 (base + gs1.length) := by
  induction gs1 generalizing base with
  | nil => simp [inBoundsReads]
  | cons g gs1 ih =>
    simp only [List.cons_append, inBoundsReads, List.length_cons, ih (base + 1), List.append_assoc]
    rw [show base + 1 + gs1.length = base + (gs1.length + 1) by omega]

private lemma inBoundsReads_length (gs : List Gate) (base : Nat) :
    (inBoundsReads gs base).length ≤ 2 * countBin gs + countNot gs := by
  induction gs generalizing base with
  | nil => simp [inBoundsReads, countBin, countNot]
  | cons g gs ih =>
    simp only [inBoundsReads, List.length_append, countBin, countNot]
    have h1 : ((usedIns g).filter (· < base)).length ≤ (usedIns g).length := List.length_filter_le _ _
    have h2 : (usedIns g).length ≤ 2 * (if isBin g then 1 else 0) + (if isNot g then 1 else 0) := by
      rcases g with ⟨op, ins⟩
      cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [usedIns, isBin, isNot]
    have h3 := ih (base + 1)
    omega

private lemma sum_count_le_length (U : Finset Nat) (L : List Nat) :
    (∑ w ∈ U, L.count w) ≤ L.length := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, Finset.sum_add_distrib]
    have h1 : (∑ w ∈ U, (if x == w then 1 else 0)) ≤ 1 := by
      by_cases hx : x ∈ U
      · have heq : (∑ w ∈ U, (if x == w then 1 else 0)) = 1 := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro b _ hbx; simp [beq_iff_eq, Ne.symm hbx]
          · intro h; exact absurd hx h
        omega
      · have heq : (∑ w ∈ U, (if x == w then 1 else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro b hb
          have hne : x ≠ b := fun h => hx (h ▸ hb)
          simp [beq_iff_eq, hne]
        omega
    omega

private lemma evalWires_length (gs : List Gate) (W : List Bool) :
    (evalWires gs W).length = W.length + gs.length := by
  induction gs generalizing W with
  | nil => simp [evalWires]
  | cons g gs ih =>
    simp only [evalWires, List.foldl_cons, List.length_cons]
    change (evalWires gs _).length = _
    rw [ih]; simp; omega

private lemma evalWires_append (gs1 gs2 : List Gate) (W : List Bool) :
    evalWires (gs1 ++ gs2) W = evalWires gs2 (evalWires gs1 W) := by
  simp [evalWires, List.foldl_append]

private lemma depWires_length (gs : List Gate) (L : List (Finset (Fin 7))) :
    (depWires gs L).length = L.length + gs.length := by
  induction gs generalizing L with
  | nil => simp [depWires]
  | cons g gs ih =>
    simp only [depWires, List.foldl_cons, List.length_cons]
    change (depWires gs _).length = _
    rw [ih]; simp; omega

private lemma depWires_append (gs1 gs2 : List Gate) (L : List (Finset (Fin 7))) :
    depWires (gs1 ++ gs2) L = depWires gs2 (depWires gs1 L) := by
  simp [depWires, List.foldl_append]

private lemma gate_eval_eq_of_usedIns (g : Gate) (W1 W2 : List Bool)
    (hlen : W1.length = W2.length)
    (hbn : isBin g = true ∨ isNot g = true)
    (heq : ∀ a ∈ usedIns g, a < W1.length → W1.getD a false = W2.getD a false) :
    g.op.eval (g.inputs.map fun i => W1.getD i false) =
      g.op.eval (g.inputs.map fun i => W2.getD i false) := by
  have hget : ∀ a ∈ usedIns g, W1.getD a false = W2.getD a false := by
    intro a ha
    by_cases hlt : a < W1.length
    · exact heq a ha hlt
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, isNot] at hbn
  · have ha := hget a (by simp [usedIns])
    have hb := hget b (by simp [usedIns])
    simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
  · have ha := hget a (by simp [usedIns])
    have hb := hget b (by simp [usedIns])
    simp [GateOp.eval] at ha hb ⊢; rw [ha, hb]
  · rfl
  · have ha := hget a (by simp [usedIns])
    simp [GateOp.eval] at ha ⊢; exact ha
  · have ha := hget a (by simp [usedIns])
    simp [GateOp.eval] at ha ⊢; exact ha
  · have ha := hget a (by simp [usedIns])
    simp [GateOp.eval] at ha ⊢; exact ha

private lemma evalWires_ignore_unread (gs : List Gate) (w : Nat) :
    ∀ (W1 W2 : List Bool),
      W1.length = W2.length →
      (∀ g ∈ gs, isBin g = true ∨ isNot g = true) →
      w ∉ inBoundsReads gs W1.length →
      (∀ k, k ≠ w → W1.getD k false = W2.getD k false) →
      ∀ k, k ≠ w → (evalWires gs W1).getD k false = (evalWires gs W2).getD k false := by
  induction gs with
  | nil => intro W1 W2 _ _ _ h k hk; exact h k hk
  | cons g gs ih =>
    intro W1 W2 hlen hbn hnw hagree
    have hnw_head : w ∉ (usedIns g).filter (· < W1.length) := by
      intro hm; apply hnw; simp [inBoundsReads, hm]
    have hnw_tail : w ∉ inBoundsReads gs (W1.length + 1) := by
      intro hm; apply hnw; simp [inBoundsReads, hm]
    have hgeval : g.op.eval (g.inputs.map fun i => W1.getD i false) =
        g.op.eval (g.inputs.map fun i => W2.getD i false) := by
      apply gate_eval_eq_of_usedIns g W1 W2 hlen (hbn g (by simp))
      intro a ha halt
      apply hagree a
      intro hEq; subst hEq; apply hnw_head; simp [ha, halt]
    apply ih (W1 ++ [g.op.eval (g.inputs.map fun i => W1.getD i false)])
      (W2 ++ [g.op.eval (g.inputs.map fun i => W2.getD i false)])
    · simp [hlen]
    · exact fun g' hg' => hbn g' (by simp [hg'])
    · simpa [List.length_append] using hnw_tail
    · intro k hk
      rw [getD_snoc, getD_snoc, hlen]
      by_cases h1 : k < W2.length
      · rw [if_pos h1, if_pos h1]; exact hagree k hk
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : k = W2.length
        · rw [if_pos h2, if_pos h2, hgeval]
        · rw [if_neg h2, if_neg h2]

private def shiftIdx (w k : Nat) : Nat := if w < k then k - 1 else k
private def shiftGate (w : Nat) (g : Gate) : Gate := ⟨g.op, g.inputs.map (shiftIdx w)⟩

private lemma evalWires_shift_unused (gs : List Gate) (w : Nat) :
    ∀ (W W' : List Bool),
      W'.length + 1 = W.length →
      w < W.length →
      (∀ g ∈ gs, isBin g = true ∨ isNot g = true) →
      w ∉ inBoundsReads gs W.length →
      (∀ k, k ≠ w → W'.getD (shiftIdx w k) false = W.getD k false) →
      ∀ k, k ≠ w → (evalWires (gs.map (shiftGate w)) W').getD (shiftIdx w k) false = (evalWires gs W).getD k false := by
  induction gs with
  | nil => intro W W' _ _ _ _ h k hk; exact h k hk
  | cons g gs ih =>
    intro W W' hlen hw hbn hnw hagree
    have hnw_head : w ∉ (usedIns g).filter (· < W.length) := by
      intro hm; apply hnw; simp [inBoundsReads, hm]
    have hnw_tail : w ∉ inBoundsReads gs (W.length + 1) := by
      intro hm; apply hnw; simp [inBoundsReads, hm]
    have hget : ∀ a ∈ usedIns g, W'.getD (shiftIdx w a) false = W.getD a false := by
      intro a ha
      by_cases hlt : a < W.length
      · apply hagree a
        intro hEq; subst hEq; apply hnw_head; simp [ha, hlt]
      · have hgt : w < a := by omega
        have hsh : shiftIdx w a = a - 1 := by simp [shiftIdx, hgt]
        rw [hsh, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
    have hgeval : (shiftGate w g).op.eval ((shiftGate w g).inputs.map fun i => W'.getD i false) =
        g.op.eval (g.inputs.map fun i => W.getD i false) := by
      have hbn0 := hbn g (by simp)
      rcases g with ⟨op, ins⟩
      cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, isNot] at hbn0
      · have ha := hget a (by simp [usedIns])
        have hb := hget b (by simp [usedIns])
        simp [shiftGate, GateOp.eval] at ha hb ⊢; rw [ha, hb]
      · have ha := hget a (by simp [usedIns])
        have hb := hget b (by simp [usedIns])
        simp [shiftGate, GateOp.eval] at ha hb ⊢; rw [ha, hb]
      · rfl
      · have ha := hget a (by simp [usedIns])
        simp [shiftGate, GateOp.eval] at ha ⊢; exact ha
      · have ha := hget a (by simp [usedIns])
        simp [shiftGate, GateOp.eval] at ha ⊢; exact ha
      · have ha := hget a (by simp [usedIns])
        simp [shiftGate, GateOp.eval] at ha ⊢; exact ha
    simp only [List.map_cons]
    apply ih (W ++ [g.op.eval (g.inputs.map fun i => W.getD i false)])
      (W' ++ [(shiftGate w g).op.eval ((shiftGate w g).inputs.map fun i => W'.getD i false)])
    · simp; omega
    · simp; omega
    · exact fun g' hg' => hbn g' (by simp [hg'])
    · simpa [List.length_append] using hnw_tail
    · intro k hk
      rw [getD_snoc, getD_snoc]
      by_cases h1 : k < W.length
      · have h1' : shiftIdx w k < W'.length := by simp only [shiftIdx]; split_ifs <;> omega
        rw [if_pos h1', if_pos h1]; exact hagree k hk
      · have h1' : ¬ shiftIdx w k < W'.length := by simp only [shiftIdx]; split_ifs <;> omega
        rw [if_neg h1', if_neg h1]
        by_cases h2 : k = W.length
        · have h2' : shiftIdx w k = W'.length := by simp only [shiftIdx]; split_ifs <;> omega
          rw [if_pos h2', if_pos h2, hgeval]
        · have h2' : shiftIdx w k ≠ W'.length := by simp only [shiftIdx]; split_ifs <;> omega
          rw [if_neg h2', if_neg h2]

private lemma remove_unused_gate (C : Circuit) (idx : Nat)
    (hfan : FanInTwo C)
    (hbn : ∀ g ∈ C.gates, isBin g = true ∨ isNot g = true)
    (hidx : idx < C.gates.length)
    (hout : C.output ≠ 7 + idx)
    (hzero : 7 + idx ∉ inBoundsReads C.gates 7) :
    HasCircuitSize 7 (fun x => C.eval (List.ofFn x)) (C.gates.length - 1) := by
  let w : Nat := 7 + idx
  let pre := C.gates.take idx
  let rest := C.gates.drop idx
  have hsplit : C.gates = pre ++ rest := (List.take_append_drop idx C.gates).symm
  have hpreLen : pre.length = idx := List.length_take_of_le (by omega)
  have hrestNe : rest ≠ [] := by
    intro he
    have : rest.length = C.gates.length - idx := List.length_drop
    rw [he] at this; simp at this; omega
  rcases rest with _ | ⟨gDead, suf⟩
  · exact absurd rfl hrestNe
  · let C' : Circuit := ⟨pre ++ suf.map (shiftGate w), shiftIdx w C.output⟩
    refine ⟨C', ?_, ?_, ?_⟩
    · intro g hg
      simp only [C', List.mem_append, List.mem_map] at hg
      rcases hg with h1 | ⟨g0, h2, rfl⟩
      · exact hfan g (by rw [hsplit]; exact List.mem_append_left _ h1)
      · have h0 := hfan g0 (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
        exact ⟨h0.1, by simp [shiftGate, h0.2]⟩
    · simp only [Circuit.size, C', List.length_append, List.length_map]
      have hlenAll : C.gates.length = pre.length + (1 + suf.length) := by
        have := congrArg List.length hsplit
        simp only [List.length_append, List.length_cons] at this
        omega
      omega
    · intro x
      change (evalWires (pre ++ suf.map (shiftGate w)) (List.ofFn x)).getD (shiftIdx w C.output) false =
        (evalWires C.gates (List.ofFn x)).getD C.output false
      rw [hsplit, evalWires_append, evalWires_append]
      let W0 := evalWires pre (List.ofFn x)
      have hW0Len : W0.length = w := by
        simp only [W0, evalWires_length, List.length_ofFn, hpreLen, w]
      have hbnSuf : ∀ g ∈ suf, isBin g = true ∨ isNot g = true :=
        fun g hg => hbn g (by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hg))
      have hnwSuf : w ∉ inBoundsReads suf (W0.length + 1) := by
        intro hm; apply hzero
        rw [hsplit, inBoundsReads_append]
        apply List.mem_append_right
        simp only [inBoundsReads, hpreLen]
        apply List.mem_append_right
        simpa [hW0Len, w] using hm
      have hstep := evalWires_shift_unused suf w
        (W0 ++ [gDead.op.eval (gDead.inputs.map fun i => W0.getD i false)]) W0
        (by simp) (by simp [hW0Len]) hbnSuf (by simpa [List.length_append] using hnwSuf)
        (fun k hk => by
          rw [getD_snoc]
          by_cases h1 : k < W0.length
          · have hsh : shiftIdx w k = k := by simp [shiftIdx]; omega
            rw [hsh, if_pos h1]
          · have hgt : w < k := by omega
            have hsh : shiftIdx w k = k - 1 := by simp [shiftIdx, hgt]
            rw [if_neg h1, if_neg (by omega), hsh, List.getD_eq_default _ _ (by omega)])
        C.output hout
      simpa [W0, evalWires, List.foldl_cons] using hstep

private lemma count_reads_ge_of_mem {gs : List Gate} {base w : Nat} (hm : w ∈ inBoundsReads gs base) :
    1 ≤ (inBoundsReads gs base).count w :=
  Nat.succ_le_of_lt (List.count_pos_iff.mpr hm)

private lemma disj_and_pool (gs tail : List Gate) :
    ∀ (L : List (Finset (Fin 7))),
      (∀ g ∈ gs, isBin g = true ∨ isNot g = true) →
      (∀ u v, u < v → v < L.length →
        1 ≤ (inBoundsReads (gs ++ tail) L.length).count u →
        1 ≤ (inBoundsReads (gs ++ tail) L.length).count v →
        Disjoint (L.getD u ∅) (L.getD v ∅)) →
      (gs ≠ [] → ∀ u, u < L.length → L.getD u ∅ ≠ ∅ →
        (inBoundsReads (gs ++ tail) L.length).count u ≤ 1) →
      (∀ k, k + 1 < gs.length →
        (inBoundsReads (gs.drop (k + 1) ++ tail) (L.length + k + 1)).count (L.length + k) ≤ 1) →
      DisjRun gs L ∧
      (∀ u v, u < v → v < (depWires gs L).length →
        1 ≤ (inBoundsReads tail (depWires gs L).length).count u →
        1 ≤ (inBoundsReads tail (depWires gs L).length).count v →
        Disjoint ((depWires gs L).getD u ∅) ((depWires gs L).getD v ∅)) := by
  induction gs with
  | nil =>
    intro L _ hpair _ _
    exact ⟨trivial, by simpa [depWires] using hpair⟩
  | cons g gs ih =>
    intro L hbn hpair huse0 hnew
    have huse := huse0 (by simp)
    let cur := (usedIns g).filter (· < L.length)
    have hcntSplit : ∀ u, (inBoundsReads ((g :: gs) ++ tail) L.length).count u =
        cur.count u + (inBoundsReads (gs ++ tail) (L.length + 1)).count u := by
      intro u; simp [List.cons_append, inBoundsReads, cur, List.count_append]
    have hdisjStep : match g.op, g.inputs with
        | GateOp.and, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
        | GateOp.or, [a, b] => Disjoint (L.getD a ∅) (L.getD b ∅)
        | _, _ => True := by
      have hpairAB : ∀ a b, cur = [a, b].filter (· < L.length) → Disjoint (L.getD a ∅) (L.getD b ∅) := by
        intro a b hcur
        by_cases ha : a < L.length
        · by_cases hb : b < L.length
          · by_cases hab : a = b
            · subst hab
              have hc2 : 2 ≤ cur.count a := by
                rw [hcur]; simp [ha]
              have hle1 : L.getD a ∅ = ∅ := by
                by_contra hne
                have := huse a ha hne
                have := hcntSplit a
                omega
              rw [hle1]; exact Finset.disjoint_empty_left _
            · have hca : 1 ≤ cur.count a := by
                rw [hcur]; apply List.count_pos_iff.mpr; simp [ha]
              have hcb : 1 ≤ cur.count b := by
                rw [hcur]; apply List.count_pos_iff.mpr; simp [hb]
              have haS := hcntSplit a
              have hbS := hcntSplit b
              rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
              · exact hpair a b hlt hb (by omega) (by omega)
              · exact (hpair b a hgt ha (by omega) (by omega)).symm
          · rw [List.getD_eq_default L ∅ (n := b) (by omega)]; exact Finset.disjoint_empty_right _
        · rw [List.getD_eq_default L ∅ (n := a) (by omega)]; exact Finset.disjoint_empty_left _
      rcases g with ⟨op, ins⟩
      cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> try exact trivial
      · exact hpairAB a b (by simp [cur, usedIns])
      · exact hpairAB a b (by simp [cur, usedIns])
    let L' := L ++ [gateDep L g]
    have hL'Len : L'.length = L.length + 1 := by simp [L']
    have hdisjWithNew : ∀ u, u < L.length →
        1 ≤ (inBoundsReads (gs ++ tail) (L.length + 1)).count u →
        Disjoint (L.getD u ∅) (gateDep L g) := by
      intro u hu hcu
      have hdisjSingle : ∀ a, a ∈ cur → Disjoint (L.getD u ∅) (L.getD a ∅) := by
        intro a ha
        have halt : a < L.length := (List.mem_filter.mp ha).2 |> of_decide_eq_true
        have hca : 1 ≤ cur.count a := Nat.succ_le_of_lt (List.count_pos_iff.mpr ha)
        by_cases hua : u = a
        · subst hua
          have htot := hcntSplit u
          have he : L.getD u ∅ = ∅ := by
            by_contra hne
            have := huse u hu hne
            omega
          rw [he]; exact Finset.disjoint_empty_left _
        · have huS := hcntSplit u
          have haS := hcntSplit a
          rcases Nat.lt_or_gt_of_ne hua with hlt | hgt
          · exact hpair u a hlt halt (by omega) (by omega)
          · exact (hpair a u hgt hu (by omega) (by omega)).symm
      have hdisjAny : ∀ a, a ∈ usedIns g → Disjoint (L.getD u ∅) (L.getD a ∅) := by
        intro a ha
        by_cases halt : a < L.length
        · exact hdisjSingle a (List.mem_filter.mpr ⟨ha, decide_eq_true halt⟩)
        · rw [List.getD_eq_default L ∅ (n := a) (by omega)]; exact Finset.disjoint_empty_right _
      have hbn0 := hbn g (by simp)
      rcases g with ⟨op, ins⟩
      cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, isNot] at hbn0 <;> simp [gateDep]
      · exact ⟨hdisjAny a (by simp [usedIns]), hdisjAny b (by simp [usedIns])⟩
      · exact ⟨hdisjAny a (by simp [usedIns]), hdisjAny b (by simp [usedIns])⟩
      · exact hdisjAny a (by simp [usedIns])
      · exact hdisjAny a (by simp [usedIns])
      · exact hdisjAny a (by simp [usedIns])
    have hrec := ih L' (fun g' hg' => hbn g' (by simp [hg'])) ?_ ?_ ?_
    · exact ⟨⟨hdisjStep, hrec.1⟩, hrec.2⟩
    · intro u v huv hv hcu hcv
      rw [hL'Len] at hv hcu hcv
      rw [getD_snoc, getD_snoc]
      by_cases hv1 : v < L.length
      · have hu1 : u < L.length := by omega
        rw [if_pos hu1, if_pos hv1]
        have huS := hcntSplit u
        have hvS := hcntSplit v
        exact hpair u v huv hv1 (by omega) (by omega)
      · have hvEq : v = L.length := by omega
        have hu1 : u < L.length := by omega
        rw [if_pos hu1, if_neg hv1, if_pos hvEq]
        exact hdisjWithNew u hu1 hcu
    · intro hgsNe u hu hne
      rw [hL'Len] at hu ⊢
      rw [getD_snoc] at hne
      by_cases hu1 : u < L.length
      · rw [if_pos hu1] at hne
        have := huse u hu1 hne
        have := hcntSplit u
        omega
      · have huEq : u = L.length := by omega
        subst huEq
        have hgsPos : 1 < (g :: gs).length := by cases gs with | nil => exact absurd rfl hgsNe | cons _ _ => simp
        simpa using hnew 0 hgsPos
    · intro k hk
      rw [hL'Len]
      have := hnew (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

private lemma evalWires_agree_on_reads (gs : List Gate) :
    ∀ (W1 W2 : List Bool),
      W1.length = W2.length →
      (∀ g ∈ gs, isBin g = true ∨ isNot g = true) →
      (∀ u, u ∈ inBoundsReads gs W1.length → W1.getD u false = W2.getD u false) →
      ∀ k, W1.length ≤ k → (evalWires gs W1).getD k false = (evalWires gs W2).getD k false := by
  induction gs with
  | nil =>
    intro W1 W2 hlen _ _ k hk
    simp only [evalWires, List.foldl_nil]
    rw [List.getD_eq_default _ _ hk, List.getD_eq_default _ _ (by omega)]
  | cons g gs ih =>
    intro W1 W2 hlen hbn hread
    have hgeval : g.op.eval (g.inputs.map fun i => W1.getD i false) =
        g.op.eval (g.inputs.map fun i => W2.getD i false) := by
      apply gate_eval_eq_of_usedIns g W1 W2 hlen (hbn g (by simp))
      intro a ha halt
      exact hread a (List.mem_append_left _ (List.mem_filter.mpr ⟨ha, decide_eq_true halt⟩))
    have hstep := ih (W1 ++ [g.op.eval (g.inputs.map fun i => W1.getD i false)])
      (W2 ++ [g.op.eval (g.inputs.map fun i => W2.getD i false)])
      (by simp [hlen])
      (fun g' hg' => hbn g' (by simp [hg']))
      (fun u hu => by
        rw [getD_snoc, getD_snoc, hlen]
        by_cases h1 : u < W2.length
        · rw [if_pos h1, if_pos h1]
          apply hread u
          apply List.mem_append_right
          simpa [List.length_append] using hu
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : u = W2.length
          · rw [if_pos h2, if_pos h2, hgeval]
          · rw [if_neg h2, if_neg h2])
    intro k hk
    by_cases heq : k = W1.length
    · subst heq
      have h1 : ∀ (gs0 : List Gate) (A : List Bool) (j : Nat), j < A.length → (evalWires gs0 A).getD j false = A.getD j false := by
        intro gs0; induction gs0 with
        | nil => intro A j _; rfl
        | cons g0 gs0 ih0 =>
          intro A j hj
          change (evalWires gs0 (A ++ [_])).getD j false = _
          rw [ih0 _ j (by simp; omega), getD_snoc, if_pos hj]
      change (evalWires gs (W1 ++ [_])).getD W1.length false = (evalWires gs (W2 ++ [_])).getD W1.length false
      rw [h1 gs _ W1.length (by simp), h1 gs _ W1.length (by simp; omega)]
      rw [getD_snoc, getD_snoc, hlen]
      simp only [lt_self_iff_false, ↓reduceIte, hgeval]
    · have hk' : (W1 ++ [g.op.eval (g.inputs.map fun i => W1.getD i false)]).length ≤ k := by simp; omega
      exact hstep k hk'

private def initDepSkip (iStar : Fin 7) : List (Finset (Fin 7)) :=
  List.ofFn fun i : Fin 7 => if i = iStar then ∅ else {i}

private def resBit : Fin 7 → Bool := ![false, true, false, false, false, false, false]
private def resEss : Fin 7 → Nat := ![126, 125, 123, 119, 111, 95, 63]
private def resX : Fin 7 → Nat := ![74, 72, 120, 116, 74, 74, 60]
private def resY : Fin 7 → Nat := ![38, 5, 19, 19, 5, 5, 19]
private def resFlip : Fin 7 → Fin 7 → Nat := ![![0, 36, 34, 34, 34, 6, 6], ![4, 0, 1, 1, 1, 4, 4], ![8, 17, 0, 1, 3, 10, 18], ![4, 17, 1, 0, 3, 6, 6], ![4, 36, 1, 1, 0, 6, 6], ![4, 17, 1, 1, 3, 0, 6], ![4, 17, 1, 1, 3, 6, 0]]
private def modWitTbl : List Nat := [0, 0, 0, 147111051392, 0, 284021555328, 34663891200, 285632135296, 0, 146574278784, 34663956736, 147111051392, 2268013396480, 627639910528, 34663891200, 554151493888, 0, 146574409856, 34703966464, 147111051392, 35167404544, 284021555328, 34712125696, 285632135296, 35167405056, 146574278784, 34703802624, 147111051392, 2268013396480, 71385600, 1099782259200, 8590033536, 0, 139058479232, 138548904192, 155700985984, 37046714880, 292611489920, 34663891200, 296369553536, 35972973568, 8536192, 34663956736, 155700985984, 2268013396480, 636229845120, 34663891200, 554218602752, 104696645632, 155164344448, 34771075328, 155700985984, 35167404544, 292611489920, 2199293886976, 16859264, 35167405056, 8536192, 34770911488, 155700985984, 2268013396480, 138494464, 2199293886976, 17179968128, 0, 139059003520, 138549428480, 147111051392, 39194722816, 284021555328, 34663891200, 285632135296, 35973497856, 146574278784, 34663956736, 147111051392, 39194722816, 627639910528, 34663891200, 554151493888, 104697169920, 146574409856, 34703966464, 147111051392, 35167404544, 284021555328, 34712125696, 285632135296, 35167405056, 146574278784, 34703802624, 147111051392, 35167404544, 71385600, 1099782259200, 8590033536, 345221632000, 139058479232, 138548904192, 550837993600, 37046714880, 16859264, 34663891200, 551920124032, 35972973568, 8536192, 34663956736, 550837993600, 39194198528, 37830784, 34663891200, 33636736, 104696645632, 69265014912, 35436136704, 8700032, 35167404544, 16859264, 36509876736, 16859264, 35167405056, 8536192, 35436135424, 8536192, 35167404544, 537150080, 2720256, 0]

private lemma res_indep :
    ∀ i : Fin 7, ∀ j : Fin 7, ¬ Nat.testBit (resEss i) j.val →
      ∀ r : Fin 128,
        f (Function.update (bits7 r.val) i (resBit i)) =
          f (Function.update (Function.update (bits7 r.val) j (!(bits7 r.val j))) i (resBit i)) := by
  intro i j; fin_cases i <;> fin_cases j <;> decide

private lemma res_flip :
    ∀ i j : Fin 7, Nat.testBit (resEss i) j.val →
      j ≠ i ∧
      bits7 (resFlip i j) j = false ∧
      f (Function.update (bits7 (resFlip i j)) i (resBit i)) = true ∧
      f (Function.update (Function.update (bits7 (resFlip i j)) j true) i (resBit i)) = false := by
  decide

private lemma res_wit :
    ∀ i : Fin 7,
      let E := maskSet (resEss i)
      let g := fun x : Fin 7 → Bool => f (Function.update x i (resBit i))
      i ∉ E ∧
      g (bits7 (resX i)) = true ∧
      g (bits7 (resY i)) = false ∧
      (∀ j ∈ E, bits7 (resX i) j = false → g (Function.update (bits7 (resX i)) j true) = false) ∧
      (∀ j ∈ E, bits7 (resY i) j ≠ false → g (Function.update (bits7 (resY i)) j false) = true) ∧
      2 ≤ (E.filter fun j : Fin 7 => bits7 (resX i) j = false ∧ bits7 (resY i) j ≠ false).card := by
  decide

private lemma mod_refute :
    ∀ s : Fin 128,
      let S := maskSet s.val
      (2 ≤ S.card ∧ S.card ≤ 6) →
      let w := modWitTbl.getD s.val 0
      let a := w &&& 127
      let b := (w >>> 7) &&& 127
      let c := (w >>> 14) &&& 127
      let d1 := (w >>> 21) &&& 127
      let d2 := (w >>> 28) &&& 127
      let d3 := (w >>> 35) &&& 127
      (a &&& s.val = a) ∧ (b &&& s.val = b) ∧ (c &&& s.val = c) ∧
      (d1 &&& s.val = 0) ∧ (d2 &&& s.val = 0) ∧ (d3 &&& s.val = 0) ∧
      f (bits7 (a ||| d1)) ≠ f (bits7 (b ||| d1)) ∧
      f (bits7 (a ||| d2)) ≠ f (bits7 (c ||| d2)) ∧
      f (bits7 (b ||| d3)) ≠ f (bits7 (c ||| d3)) := by
  decide

private lemma res_not_unateRO (i : Fin 7) {S : Finset (Fin 7)}
    (hU : UnateRO S (fun x : Fin 7 → Bool => f (Function.update x i (resBit i)))) : False := by
  let g : (Fin 7 → Bool) → Bool := fun x => f (Function.update x i (resBit i))
  let E : Finset (Fin 7) := maskSet (resEss i)
  have hdepE : DepOnly E g := by
    apply depOnly_of_indep
    intro j hjE x
    have hnb : ¬ Nat.testBit (resEss i) j.val := by simpa [E, maskSet] using hjE
    have h := res_indep i j hnb ⟨tableIndex x, tableIndex_lt x⟩
    simpa [g, bits7_tableIndex] using h
  have hsub : E ⊆ S := by
    intro j hjE
    by_contra hjS
    have hnb : Nat.testBit (resEss i) j.val := by simpa [E, maskSet] using hjE
    obtain ⟨_, _, hf0, hf1⟩ := res_flip i j hnb
    have heq := hU.1 (bits7 (resFlip i j)) (Function.update (bits7 (resFlip i j)) j true)
      (fun k hk => by rw [Function.update_of_ne (fun (he : k = j) => by subst he; exact hjS hk)])
    change f (Function.update (bits7 (resFlip i j)) i (resBit i)) =
      f (Function.update (Function.update (bits7 (resFlip i j)) j true) i (resBit i)) at heq
    rw [hf0, hf1] at heq; cases heq
  have hUE : UnateRO E g := unateRO_shrink hU hsub hdepE
  obtain ⟨_, p, hmon, hro⟩ := hUE
  have hpFalse : ∀ j ∈ E, p j = false := by
    intro j hjE
    cases hpj : p j
    · rfl
    · exfalso
      have hnb : Nat.testBit (resEss i) j.val := by simpa [E, maskSet] using hjE
      obtain ⟨_, _, hf0, hf1⟩ := res_flip i j hnb
      have hdom : ∀ k ∈ E,
          bits7 (resFlip i j) k = p k → Function.update (bits7 (resFlip i j)) j true k = p k := by
        intro k _ hk
        by_cases hkj : k = j
        · subst hkj; simp [hpj]
        · rwa [Function.update_of_ne hkj]
      have hmonRes := hmon (bits7 (resFlip i j)) (Function.update (bits7 (resFlip i j)) j true) hdom hf0
      change f (Function.update (Function.update (bits7 (resFlip i j)) j true) i (resBit i)) = true at hmonRes
      rw [hmonRes] at hf1; cases hf1
  obtain ⟨_, hxW, hyW, hminW, hmaxW, hcardW⟩ := res_wit i
  have hle1 := hro (bits7 (resX i)) (bits7 (resY i)) hxW hyW
    (fun j hjE hj => by rw [hpFalse j hjE] at hj ⊢; exact hminW j hjE hj)
    (fun j hjE hj => by rw [hpFalse j hjE] at hj ⊢; exact hmaxW j hjE hj)
  have hfeq : (E.filter fun j : Fin 7 => bits7 (resX i) j = p j ∧ bits7 (resY i) j ≠ p j) =
      (E.filter fun j : Fin 7 => bits7 (resX i) j = false ∧ bits7 (resY i) j ≠ false) := by
    ext j; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hjE, h1, h2⟩; exact ⟨hjE, by rwa [hpFalse j hjE] at h1, by rwa [hpFalse j hjE] at h2⟩
    · rintro ⟨hjE, h1, h2⟩; exact ⟨hjE, by rwa [hpFalse j hjE], by rwa [hpFalse j hjE]⟩
  rw [hfeq] at hle1
  have hcardW' : 2 ≤ (E.filter fun j : Fin 7 => bits7 (resX i) j = false ∧ bits7 (resY i) j ≠ false).card := hcardW
  omega

private lemma no_oneBitModule (S : Finset (Fin 7)) (hlo : 2 ≤ S.card) (hhi : S.card ≤ 6)
    (h : (Fin 7 → Bool) → Bool) (hdep : DepOnly S h)
    (hmod : ∀ x y : Fin 7 → Bool, (∀ i, i ∉ S → x i = y i) → h x = h y → f x = f y) : False := by
  let s : Nat := tableIndex (fun i : Fin 7 => decide (i ∈ S))
  have hsLt : s < 128 := tableIndex_lt _
  have hS_eq : maskSet s = S := by
    ext i
    simp only [maskSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hb := congrFun (bits7_tableIndex (fun j : Fin 7 => decide (j ∈ S))) i
    simp only [bits7] at hb
    change Nat.testBit s i.val = decide (i ∈ S) at hb
    rw [hb]; simp
  have hlo' : 2 ≤ (maskSet s).card := by rw [hS_eq]; exact hlo
  have hhi' : (maskSet s).card ≤ 6 := by rw [hS_eq]; exact hhi
  obtain ⟨haS, hbS, hcS, hd1S, hd2S, hd3S, hne1, hne2, hne3⟩ := mod_refute ⟨s, hsLt⟩ ⟨hlo', hhi'⟩
  let w := modWitTbl.getD s 0
  let a := w &&& 127
  let b := (w >>> 7) &&& 127
  let c := (w >>> 14) &&& 127
  let d1 := (w >>> 21) &&& 127
  let d2 := (w >>> 28) &&& 127
  let d3 := (w >>> 35) &&& 127
  have hbitOrIn : ∀ (u d : Nat), d &&& s = 0 → ∀ i ∈ S, bits7 (u ||| d) i = bits7 u i := by
    intro u d hd0 i hi
    have his : Nat.testBit s i.val = true := by rw [← hS_eq] at hi; simpa [maskSet] using hi
    have hdi : Nat.testBit d i.val = false := by
      have h0 : Nat.testBit (d &&& s) i.val = false := by rw [hd0]; simp
      rw [Nat.testBit_and, his, Bool.and_true] at h0; exact h0
    simp [bits7, Nat.testBit_or, hdi]
  have hbitOrOut : ∀ (u d : Nat), u &&& s = u → ∀ i, i ∉ S → bits7 (u ||| d) i = bits7 d i := by
    intro u d hu i hni
    have his : Nat.testBit s i.val = false := by
      rw [← hS_eq] at hni; simpa [maskSet] using hni
    have hui : Nat.testBit u i.val = false := by
      have h0 : Nat.testBit (u &&& s) i.val = Nat.testBit u i.val := congrArg (fun n => Nat.testBit n i.val) hu
      rw [Nat.testBit_and, his, Bool.and_false] at h0; exact h0.symm
    simp [bits7, Nat.testBit_or, hui]
  have hpairContra : ∀ (u v d : Nat), u &&& s = u → v &&& s = v → d &&& s = 0 →
      h (bits7 u) = h (bits7 v) → f (bits7 (u ||| d)) = f (bits7 (v ||| d)) := by
    intro u v d hu hv hd huv
    apply hmod
    · intro i hni; rw [hbitOrOut u d hu i hni, hbitOrOut v d hv i hni]
    · rw [hdep _ _ (hbitOrIn u d hd), hdep _ _ (hbitOrIn v d hd), huv]
  cases hha : h (bits7 a) <;> cases hhb : h (bits7 b) <;> cases hhc : h (bits7 c)
  · exact hne1 (hpairContra a b d1 haS hbS hd1S (by rw [hha, hhb]))
  · exact hne1 (hpairContra a b d1 haS hbS hd1S (by rw [hha, hhb]))
  · exact hne2 (hpairContra a c d2 haS hcS hd2S (by rw [hha, hhc]))
  · exact hne3 (hpairContra b c d3 hbS hcS hd3S (by rw [hhb, hhc]))
  · exact hne3 (hpairContra b c d3 hbS hcS hd3S (by rw [hhb, hhc]))
  · exact hne2 (hpairContra a c d2 haS hcS hd2S (by rw [hha, hhc]))
  · exact hne1 (hpairContra a b d1 haS hbS hd1S (by rw [hha, hhb]))
  · exact hne1 (hpairContra a b d1 haS hbS hd1S (by rw [hha, hhb]))

private lemma lower9 (t : Nat) (h : HasCircuitSize 7 f t) : 9 ≤ t := by
  by_contra hlt
  have hge8 : 8 ≤ t := lower8 t h
  obtain ⟨C, hfan, hsz, hev⟩ := h
  have hlen8 : C.gates.length = 8 := by
    have hle8 : C.gates.length ≤ 8 := by unfold Circuit.size at hsz; omega
    by_contra hne8
    have hle7 : C.gates.length ≤ 7 := by omega
    have := lower8 7 ⟨C, hfan, by unfold Circuit.size; omega, hev⟩
    omega
  have hok : ∀ g ∈ C.gates, isOk g := hfan
  have hinitLen : ∀ x : Fin 7 → Bool, (List.ofFn x).length = initDep.length := by
    intro x; simp [initDep]
  have hnotPos : 1 ≤ countNot C.gates := by
    by_contra h0
    have hallNN : ∀ g ∈ C.gates, isOk g ∧ isNot g = false := by
      have hcz : countNot C.gates = 0 := by omega
      have haux : ∀ gs : List Gate, countNot gs = 0 → ∀ g ∈ gs, isNot g = false := by
        intro gs hgs; induction gs with
        | nil => intro g hg; simp at hg
        | cons g0 gs ih =>
          simp only [countNot] at hgs
          intro g' hg'
          rcases List.mem_cons.mp hg' with rfl | hg'
          · cases h : isNot g' <;> simp_all
          · exact ih (by cases isNot g0 <;> simp_all) g' hg'
      exact fun g hg => ⟨hok g hg, haux C.gates hcz g hg⟩
    obtain ⟨_, hfx, hfy⟩ := f_negFlip 0
    have hxy : ∀ i : Fin 7, bits7 (negFlipRow 0) i = true → Function.update (bits7 (negFlipRow 0)) 0 true i = true := by
      intro i hi
      by_cases h0i : i = 0
      · subst h0i; simp
      · rwa [Function.update_of_ne h0i]
    have hm := noNot_monotone C.gates (fun x => List.ofFn x) hallNN (fun a b hab => by
      refine ⟨by simp, fun j hj => ?_⟩
      by_cases hj7 : j < 7
      · rw [getD_ofFn_lt a false hj7] at hj
        rw [getD_ofFn_lt b false hj7]
        exact hab ⟨j, hj7⟩ hj
      · rw [getD_ofFn_ge a false (by omega)] at hj; cases hj) _ _ hxy C.output
    have hfx' : (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).getD C.output false = true := by
      change C.eval (List.ofFn (bits7 (negFlipRow 0))) = true; rw [hev]; exact hfx
    have hfy' : (evalWires C.gates (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true))).getD C.output false = true :=
      hm hfx'
    change C.eval (List.ofFn (Function.update (bits7 (negFlipRow 0)) 0 true)) = true at hfy'
    rw [hev] at hfy'; rw [hfy'] at hfy; cases hfy
  have hnotLe1 : countNot C.gates ≤ 1 := by
    by_contra hgt1
    have hbinLe6 : countBin C.gates ≤ 6 := by
      have := countBin_add_countNot C.gates; omega
    have hinitU : ∀ j, UnateRO (initDep.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) := by
      intro j
      by_cases hj : j < 7
      · have h1 : initDep.getD j ∅ = {⟨j, hj⟩} := getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj
        have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j, hj⟩) := by
          funext x; exact getD_ofFn_lt x false hj
        rw [h1, h2]; exact unateRO_var ⟨j, hj⟩
      · have h1 : initDep.getD j ∅ = ∅ := getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (by omega)
        have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
          funext x; exact getD_ofFn_ge x false (by omega)
        rw [h1, h2]; exact unateRO_const false
    have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
      have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
        (fun j => (hinitU j).1) C.output
      have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
        funext x; exact hev x
      rwa [h2] at h1
    have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hni
      obtain ⟨_, hf0, hf1⟩ := f_negFlip i
      have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
        (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
      rw [hf0, hf1] at heq; cases heq
    have hinitCol : GoodCol initDep id := by
      intro j u hu v hv
      unfold initDep at hu hv
      by_cases hj : j < 7
      · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
        simp only [Finset.mem_singleton] at hu hv; rw [hu, hv]
      · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu; simp at hu
    obtain ⟨col', hgc', hbd', hnd'⟩ := coloring_bound C.gates initDep id hinitCol
    have hcolCard1 : (Finset.univ.image col').card = 1 := by
      have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
        hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
      have himg : Finset.univ.image col' = {col' 0} := by
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; exact hconst i
        · rintro rfl; exact ⟨0, rfl⟩
      rw [himg]; simp
    have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
    have hdisj : DisjRun C.gates initDep := by
      by_contra hnd; have := hnd' hnd; omega
    have hUout : UnateRO Finset.univ f := by
      have h1 := disjRun_unateRO C.gates initDep (fun x => List.ofFn x) hinitLen hok hdisj hinitU C.output
      have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
        funext x; exact hev x
      rw [houtUniv, h2] at h1; exact h1
    obtain ⟨_, p, hmon, hro⟩ := hUout
    have hpFalse : ∀ i : Fin 7, p i = false := by
      intro i; cases hpi : p i
      · rfl
      · exfalso; obtain ⟨_, hf0, hf1⟩ := f_negFlip i
        have hdom : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
            bits7 (negFlipRow i) j = p j → Function.update (bits7 (negFlipRow i)) i true j = p j := by
          intro j _ hj; by_cases hji : j = i
          · subst hji; simp [hpi]
          · rwa [Function.update_of_ne hji]
        have := hmon (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true) hdom hf0
        rw [this] at hf1; cases hf1
    obtain ⟨hxW, hyW, hminW, hmaxW, hcardW⟩ := wit_props
    have hle1 := hro xWit yWit hxW hyW
      (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hminW i hi)
      (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hmaxW i hi)
    have hfeq : (Finset.univ.filter fun i : Fin 7 => xWit i = p i ∧ yWit i ≠ p i) =
        (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false) := by
      ext i; simp [hpFalse i]
    rw [hfeq] at hle1; omega
  have hnotEq1 : countNot C.gates = 1 := by omega
  have hbinEq7 : countBin C.gates = 7 := by
    have hsum := countBin_add_countNot C.gates
    have hbinGe6 : 6 ≤ countBin C.gates := by
      have hinitCol : GoodCol initDep id := by
        intro j u hu v hv
        unfold initDep at hu hv
        by_cases hj : j < 7
        · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
          simp only [Finset.mem_singleton] at hu hv; rw [hu, hv]
        · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu; simp at hu
      have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
        have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
          (fun j x y hxy => by
            dsimp only
            by_cases hj : j < 7
            · rw [getD_ofFn_lt x false hj, getD_ofFn_lt y false hj]
              unfold initDep at hxy
              rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hxy
              exact hxy ⟨j, hj⟩ (by simp)
            · rw [getD_ofFn_ge x false (j := j) (by omega), getD_ofFn_ge y false (j := j) (by omega)])
          C.output
        have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
          funext x; exact hev x
        rwa [h2] at h1
      have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hni
        obtain ⟨_, hf0, hf1⟩ := f_negFlip i
        have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
          (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
        rw [hf0, hf1] at heq; cases heq
      obtain ⟨col', hgc', hbd', _⟩ := coloring_bound C.gates initDep id hinitCol
      have hcolCard1 : (Finset.univ.image col').card = 1 := by
        have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
          hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
        have himg : Finset.univ.image col' = {col' 0} := by
          ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · rintro ⟨i, rfl⟩; exact hconst i
          · rintro rfl; exact ⟨0, rfl⟩
        rw [himg]; simp
      have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
      omega
    by_contra hne7
    have hbin6 : countBin C.gates = 6 := by omega
    have hinitU : ∀ j, UnateRO (initDep.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) := by
      intro j; by_cases hj : j < 7
      · have h1 : initDep.getD j ∅ = {⟨j, hj⟩} := getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj
        have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j, hj⟩) := by
          funext x; exact getD_ofFn_lt x false hj
        rw [h1, h2]; exact unateRO_var ⟨j, hj⟩
      · have h1 : initDep.getD j ∅ = ∅ := getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (by omega)
        have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
          funext x; exact getD_ofFn_ge x false (by omega)
        rw [h1, h2]; exact unateRO_const false
    have hdepOut : DepOnly ((depWires C.gates initDep).getD C.output ∅) f := by
      have h1 := eval_gateDep_depOnly C.gates initDep (fun x => List.ofFn x) hinitLen hok
        (fun j => (hinitU j).1) C.output
      have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
        funext x; exact hev x
      rwa [h2] at h1
    have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hni
      obtain ⟨_, hf0, hf1⟩ := f_negFlip i
      have heq := hdepOut (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
        (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
      rw [hf0, hf1] at heq; cases heq
    have hinitCol : GoodCol initDep id := by
      intro j u hu v hv; unfold initDep at hu hv; by_cases hj : j < 7
      · rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hu hv
        simp only [Finset.mem_singleton] at hu hv; rw [hu, hv]
      · rw [getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (j := j) (by omega)] at hu; simp at hu
    obtain ⟨col', hgc', hbd', hnd'⟩ := coloring_bound C.gates initDep id hinitCol
    have hcolCard1 : (Finset.univ.image col').card = 1 := by
      have hconst : ∀ i : Fin 7, col' i = col' 0 := fun i =>
        hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) 0 (by rw [houtUniv]; exact Finset.mem_univ _)
      have himg : Finset.univ.image col' = {col' 0} := by
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; exact hconst i
        · rintro rfl; exact ⟨0, rfl⟩
      rw [himg]; simp
    have hinitCard : (Finset.univ.image (id : Fin 7 → Fin 7)).card = 7 := by decide
    have hdisj : DisjRun C.gates initDep := by by_contra hnd; have := hnd' hnd; omega
    have hUout : UnateRO Finset.univ f := by
      have h1 := disjRun_unateRO C.gates initDep (fun x => List.ofFn x) hinitLen hok hdisj hinitU C.output
      have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
        funext x; exact hev x
      rw [houtUniv, h2] at h1; exact h1
    obtain ⟨_, p, hmon, hro⟩ := hUout
    have hpFalse : ∀ i : Fin 7, p i = false := by
      intro i; cases hpi : p i
      · rfl
      · exfalso; obtain ⟨_, hf0, hf1⟩ := f_negFlip i
        have hdom : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
            bits7 (negFlipRow i) j = p j → Function.update (bits7 (negFlipRow i)) i true j = p j := by
          intro j _ hj; by_cases hji : j = i
          · subst hji; simp [hpi]
          · rwa [Function.update_of_ne hji]
        have := hmon (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true) hdom hf0
        rw [this] at hf1; cases hf1
    obtain ⟨hxW, hyW, hminW, hmaxW, hcardW⟩ := wit_props
    have hle1 := hro xWit yWit hxW hyW
      (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hminW i hi)
      (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hmaxW i hi)
    have hfeq : (Finset.univ.filter fun i : Fin 7 => xWit i = p i ∧ yWit i ≠ p i) =
        (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false) := by
      ext i; simp [hpFalse i]
    rw [hfeq] at hle1; omega
  have hallBN : ∀ g ∈ C.gates, isBin g = true ∨ isNot g = true := by
    have haux : ∀ gs : List Gate, countBin gs + countNot gs = gs.length → ∀ g ∈ gs, isBin g = true ∨ isNot g = true := by
      intro gs; induction gs with
      | nil => intro _ g hg; simp at hg
      | cons g0 gs ih =>
        intro heq g' hg'
        simp only [countBin, countNot, List.length_cons] at heq
        have hsumTail := countBin_add_countNot gs
        have hdisj0 : ¬ (isBin g0 = true ∧ isNot g0 = true) := by
          rcases g0 with ⟨op, ins⟩; cases op <;> simp [isBin, isNot]
        rcases List.mem_cons.mp hg' with rfl | hg'
        · cases hb : isBin g' <;> cases hn : isNot g' <;> simp_all <;> omega
        · apply ih (by cases hb : isBin g0 <;> cases hn : isNot g0 <;> simp_all <;> omega) g' hg'
    exact haux C.gates (by omega)
  have hreadsLen : (inBoundsReads C.gates 7).length ≤ 15 := by
    have := inBoundsReads_length C.gates 7; omega
  have houtLt15 : C.output < 15 := by
    by_contra hge
    obtain ⟨_, hf0, _⟩ := f_negFlip 0
    have hev0 := hev (bits7 (negFlipRow 0))
    change (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).getD C.output false = f (bits7 (negFlipRow 0)) at hev0
    have hlenW : (evalWires C.gates (List.ofFn (bits7 (negFlipRow 0)))).length = 15 := by
      rw [evalWires_length, List.length_ofFn, hlen8]
    rw [List.getD_eq_default _ _ (by omega)] at hev0
    rw [hf0] at hev0; cases hev0
  have houtGe7 : 7 ≤ C.output := by
    by_contra hlt7
    let i0 : Fin 7 := ⟨C.output, by omega⟩
    obtain ⟨hx0, hf0, _⟩ := f_negFlip i0
    have h1 : ∀ (gs0 : List Gate) (A : List Bool) (j : Nat), j < A.length → (evalWires gs0 A).getD j false = A.getD j false := by
      intro gs0; induction gs0 with
      | nil => intro A j _; rfl
      | cons g0 gs0 ih0 =>
        intro A j hj
        change (evalWires gs0 (A ++ [_])).getD j false = _
        rw [ih0 _ j (by simp; omega), getD_snoc, if_pos hj]
    have hev0 := hev (bits7 (negFlipRow i0))
    change (evalWires C.gates (List.ofFn (bits7 (negFlipRow i0)))).getD i0.val false = f (bits7 (negFlipRow i0)) at hev0
    rw [h1 C.gates _ i0.val (by simp), getD_ofFn_lt _ false i0.isLt, hx0, hf0] at hev0
    cases hev0
  have hfanGe1 : ∀ w, w < 15 → w ≠ C.output → 1 ≤ (inBoundsReads C.gates 7).count w := by
    intro w hw hne
    by_contra h0
    have hnm : w ∉ inBoundsReads C.gates 7 := by
      intro hm; have := count_reads_ge_of_mem hm; omega
    by_cases hw7 : w < 7
    · let i0 : Fin 7 := ⟨w, hw7⟩
      obtain ⟨_, hf0, hf1⟩ := f_negFlip i0
      have heq := evalWires_ignore_unread C.gates w
        (List.ofFn (bits7 (negFlipRow i0)))
        (List.ofFn (Function.update (bits7 (negFlipRow i0)) i0 true))
        (by simp) hallBN (by simpa [List.length_ofFn] using hnm)
        (fun k hk => by
          by_cases hk7 : k < 7
          · rw [getD_ofFn_lt _ false hk7, getD_ofFn_lt _ false hk7]
            rw [Function.update_of_ne (fun hEq => hk (congrArg Fin.val hEq))]
          · rw [getD_ofFn_ge _ false (j := k) (by omega), getD_ofFn_ge _ false (j := k) (by omega)])
        C.output (Ne.symm hne)
      change C.eval (List.ofFn (bits7 (negFlipRow i0))) =
        C.eval (List.ofFn (Function.update (bits7 (negFlipRow i0)) i0 true)) at heq
      rw [hev, hev, hf0, hf1] at heq; cases heq
    · have hidx : w - 7 < C.gates.length := by omega
      have hsub := remove_unused_gate C (w - 7) hfan hallBN hidx
        (by omega) (by simpa [show 7 + (w - 7) = w by omega] using hnm)
      have hfun : (fun x => C.eval (List.ofFn x)) = f := funext hev
      rw [hfun, hlen8] at hsub
      have := lower8 7 hsub
      omega
  have hcnt14 : (inBoundsReads C.gates 7).count 14 = 0 := by
    have hltAll : ∀ gs : List Gate, ∀ base : Nat, ∀ u ∈ inBoundsReads gs base, u < base + gs.length := by
      intro gs; induction gs with
      | nil => intro base u hu; simp [inBoundsReads] at hu
      | cons g gs ih =>
        intro base u hu
        simp only [inBoundsReads, List.mem_append, List.mem_filter, decide_eq_true_eq] at hu
        rcases hu with ⟨_, hlt⟩ | htail
        · simp; omega
        · have := ih (base + 1) u htail; simp; omega
    have hnm14 : 14 ∉ inBoundsReads C.gates 7 := by
      intro hm
      have haux : ∀ gs : List Gate, ∀ base : Nat, ∀ u ∈ inBoundsReads gs base, u < base + gs.length - 1 := by
        intro gs; induction gs with
        | nil => intro base u hu; simp [inBoundsReads] at hu
        | cons g gs ih =>
          intro base u hu
          simp only [inBoundsReads, List.mem_append, List.mem_filter, decide_eq_true_eq] at hu
          rcases hu with ⟨_, hlt⟩ | htail
          · simp; omega
          · have := ih (base + 1) u htail
            cases gs with
            | nil => simp [inBoundsReads] at htail
            | cons g2 gs2 => simp at this ⊢; omega
      have := haux C.gates 7 14 hm
      omega
    exact List.count_eq_zero.mpr hnm14
  have houtEq14 : C.output = 14 := by
    by_contra hne
    have := hfanGe1 14 (by omega) (Ne.symm hne)
    omega
  have hUsum : (∑ w ∈ Finset.range 14, (inBoundsReads C.gates 7).count w) ≤ 15 :=
    (sum_count_le_length (Finset.range 14) (inBoundsReads C.gates 7)).trans hreadsLen
  have hUge1 : ∀ w ∈ Finset.range 14, 1 ≤ (inBoundsReads C.gates 7).count w := fun w hw =>
    hfanGe1 w (by simp at hw; omega) (by simp at hw; omega)
  have hpig : ∃ wStar < 14, ∀ w < 14, w ≠ wStar → (inBoundsReads C.gates 7).count w = 1 := by
    by_cases hall1 : ∀ w ∈ Finset.range 14, (inBoundsReads C.gates 7).count w = 1
    · exact ⟨0, by omega, fun w hw _ => hall1 w (Finset.mem_range.mpr hw)⟩
    · push_neg at hall1
      obtain ⟨wStar, hwStarMem, hne1⟩ := hall1
      have hwStarLt : wStar < 14 := Finset.mem_range.mp hwStarMem
      have hge2 : 2 ≤ (inBoundsReads C.gates 7).count wStar := by
        have := hUge1 wStar hwStarMem; omega
      refine ⟨wStar, hwStarLt, fun w hw hne => ?_⟩
      have hwMem : w ∈ Finset.range 14 := Finset.mem_range.mpr hw
      have hge1w := hUge1 w hwMem
      by_contra hne1w
      have hge2w : 2 ≤ (inBoundsReads C.gates 7).count w := by omega
      let R := (Finset.range 14).erase wStar |>.erase w
      have hRcard : R.card = 12 := by
        have h1 : w ∈ (Finset.range 14).erase wStar := Finset.mem_erase.mpr ⟨hne, hwMem⟩
        have h2 : ((Finset.range 14).erase wStar).card = 13 := by
          rw [Finset.card_erase_of_mem hwStarMem, Finset.card_range]
        rw [Finset.card_erase_of_mem h1, h2]
      have hRsum : 12 ≤ ∑ x ∈ R, (inBoundsReads C.gates 7).count x := by
        calc 12 = ∑ _ ∈ R, 1 := by simp [hRcard]
          _ ≤ ∑ x ∈ R, (inBoundsReads C.gates 7).count x :=
            Finset.sum_le_sum fun x hx => hUge1 x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
      have hsplit1 : (∑ x ∈ Finset.range 14, (inBoundsReads C.gates 7).count x) =
          (inBoundsReads C.gates 7).count wStar + ∑ x ∈ (Finset.range 14).erase wStar, (inBoundsReads C.gates 7).count x :=
        (Finset.add_sum_erase _ _ hwStarMem).symm
      have hsplit2 : (∑ x ∈ (Finset.range 14).erase wStar, (inBoundsReads C.gates 7).count x) =
          (inBoundsReads C.gates 7).count w + ∑ x ∈ R, (inBoundsReads C.gates 7).count x :=
        (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, hwMem⟩)).symm
      omega
  obtain ⟨wStar, hwStarLt, hrest1⟩ := hpig
  have hcase1 : ∀ iStar : Fin 7,
      (∀ w < 14, w ≠ iStar.val → (inBoundsReads C.gates 7).count w = 1) → False := by
    intro iStar h1
    let L0 := initDepSkip iStar
    have hL0Len : L0.length = 7 := by simp [L0, initDepSkip]
    have hpool := disj_and_pool C.gates [] L0 hallBN
      (fun u v huv hv _ _ => by
        rw [hL0Len] at hv
        unfold L0 initDepSkip
        rw [getD_ofFn_lt _ ∅ (by omega), getD_ofFn_lt _ ∅ hv]
        split_ifs <;> simp [Fin.ext_iff, Nat.ne_of_lt huv])
      (fun _ u hu hne => by
        rw [hL0Len] at hu ⊢
        have hneI : u ≠ iStar.val := by
          intro he; apply hne
          unfold L0 initDepSkip
          rw [getD_ofFn_lt _ ∅ hu]
          have hfeq : (⟨u, hu⟩ : Fin 7) = iStar := Fin.ext he
          simp [hfeq]
        simpa [List.append_nil] using (h1 u (by omega) hneI).le)
      (fun k hk => by
        rw [hL0Len]
        have hle : (inBoundsReads (C.gates.drop (k + 1)) (7 + k + 1)).count (7 + k) ≤
            (inBoundsReads C.gates 7).count (7 + k) := by
          have hsp := (List.take_append_drop (k + 1) C.gates).symm
          have htkLen : (C.gates.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          have hbr : inBoundsReads C.gates 7 =
              inBoundsReads (C.gates.take (k + 1)) 7 ++ inBoundsReads (C.gates.drop (k + 1)) (7 + (k + 1)) := by
            conv_lhs => rw [hsp]
            rw [inBoundsReads_append, htkLen]
          rw [hbr, List.count_append]
          have : 7 + (k + 1) = 7 + k + 1 := by omega
          rw [this]; omega
        have := h1 (7 + k) (by omega) (by omega)
        simp only [List.append_nil]; omega)
    let gStar : (Fin 7 → Bool) → Bool := fun x => f (Function.update x iStar (resBit iStar))
    have hinitU : ∀ j, UnateRO (L0.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) := by
      intro j
      by_cases hj : j < 7
      · unfold L0 initDepSkip
        rw [getD_ofFn_lt _ ∅ hj]
        have hfn : (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) =
            (fun x => Function.update x iStar (resBit iStar) ⟨j, hj⟩) := by
          funext x; exact getD_ofFn_lt _ false hj
        rw [hfn]
        by_cases hji : (⟨j, hj⟩ : Fin 7) = iStar
        · rw [if_pos hji, hji]
          simpa using unateRO_const (resBit iStar)
        · rw [if_neg hji]
          have hfn2 : (fun x : Fin 7 → Bool => Function.update x iStar (resBit iStar) ⟨j, hj⟩) = (fun x => x ⟨j, hj⟩) := by
            funext x; exact Function.update_of_ne hji _ _
          rw [hfn2]; exact unateRO_var ⟨j, hj⟩
      · have h1' : L0.getD j ∅ = ∅ := getD_ofFn_ge _ ∅ (j := j) (by omega)
        have h2' : (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) = (fun _ => false) := by
          funext x; exact getD_ofFn_ge _ false (j := j) (by omega)
        rw [h1', h2']; exact unateRO_const false
    have hU := disjRun_unateRO C.gates L0 (fun x => List.ofFn (Function.update x iStar (resBit iStar)))
      (fun x => by simp [L0, initDepSkip]) hok hpool.1 hinitU C.output
    have heqG : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn (Function.update x iStar (resBit iStar)))).getD C.output false) = gStar := by
      funext x; exact hev (Function.update x iStar (resBit iStar))
    rw [heqG] at hU
    exact res_not_unateRO iStar hU
  by_cases hwLe1 : (inBoundsReads C.gates 7).count wStar ≤ 1
  · apply hcase1 0
    intro w hw _
    by_cases hww : w = wStar
    · subst hww; have := hUge1 w (Finset.mem_range.mpr hw); omega
    · exact hrest1 w hw hww
  have hwGe2 : 2 ≤ (inBoundsReads C.gates 7).count wStar := by omega
  by_cases hw7 : wStar < 7
  · exact hcase1 ⟨wStar, hw7⟩ hrest1
  · let kSplit : Nat := wStar - 6
    have hkLe : kSplit ≤ 7 := by omega
    have hkPos : 1 ≤ kSplit := by omega
    let pre := C.gates.take kSplit
    let suf := C.gates.drop kSplit
    have hsplit : C.gates = pre ++ suf := (List.take_append_drop kSplit C.gates).symm
    have hpreLen : pre.length = kSplit := List.length_take_of_le (by omega)
    have hbnPre : ∀ g ∈ pre, isBin g = true ∨ isNot g = true :=
      fun g hg => hallBN g (by rw [hsplit]; exact List.mem_append_left _ hg)
    have hbnSuf : ∀ g ∈ suf, isBin g = true ∨ isNot g = true :=
      fun g hg => hallBN g (by rw [hsplit]; exact List.mem_append_right _ hg)
    have hokPre : ∀ g ∈ pre, isOk g := fun g hg => hok g (by rw [hsplit]; exact List.mem_append_left _ hg)
    have hokSuf : ∀ g ∈ suf, isOk g := fun g hg => hok g (by rw [hsplit]; exact List.mem_append_right _ hg)
    have hpoolPre := disj_and_pool pre suf initDep hbnPre
      (fun u v huv hv _ _ => by
        have hlen7 : initDep.length = 7 := by simp [initDep]
        rw [hlen7] at hv
        unfold initDep
        rw [getD_ofFn_lt _ ∅ (by omega), getD_ofFn_lt _ ∅ hv]
        simp [Fin.ext_iff, Nat.ne_of_lt huv])
      (fun _ u hu _ => by
        have hlen7 : initDep.length = 7 := by simp [initDep]
        rw [hlen7] at hu ⊢
        rw [← hsplit]
        exact (hrest1 u (by omega) (by omega)).le)
      (fun k hk => by
        have hlen7 : initDep.length = 7 := by simp [initDep]
        rw [hlen7]
        have hle : (inBoundsReads (pre.drop (k + 1) ++ suf) (7 + k + 1)).count (7 + k) ≤
            (inBoundsReads C.gates 7).count (7 + k) := by
          have hsp2 : C.gates = pre.take (k + 1) ++ (pre.drop (k + 1) ++ suf) := by
            rw [← List.append_assoc, List.take_append_drop, ← hsplit]
          have htkLen : (pre.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          have hbr : inBoundsReads C.gates 7 =
              inBoundsReads (pre.take (k + 1)) 7 ++ inBoundsReads (pre.drop (k + 1) ++ suf) (7 + (k + 1)) := by
            conv_lhs => rw [hsp2]
            rw [inBoundsReads_append, htkLen]
          rw [hbr, List.count_append]
          have : 7 + (k + 1) = 7 + k + 1 := by omega
          rw [this]; omega
        have := hrest1 (7 + k) (by omega) (by omega)
        omega)
    let Lpre := depWires pre initDep
    have hLpreLen : Lpre.length = wStar + 1 := by
      simp only [Lpre, depWires_length, initDep, List.length_ofFn, hpreLen]; omega
    let S : Finset (Fin 7) := Lpre.getD wStar ∅
    let hW : (Fin 7 → Bool) → Bool := fun x => (evalWires pre (List.ofFn x)).getD wStar false
    have hdepPre : ∀ j, DepOnly (Lpre.getD j ∅) (fun x => (evalWires pre (List.ofFn x)).getD j false) :=
      eval_gateDep_depOnly pre initDep (fun x => List.ofFn x) hinitLen hokPre (fun j x y hxy => by
        dsimp only
        by_cases hj : j < 7
        · rw [getD_ofFn_lt x false hj, getD_ofFn_lt y false hj]
          unfold initDep at hxy
          rw [getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj] at hxy
          exact hxy ⟨j, hj⟩ (by simp)
        · rw [getD_ofFn_ge x false (j := j) (by omega), getD_ofFn_ge y false (j := j) (by omega)])
    have hdepW : DepOnly S hW := hdepPre wStar
    have hpreReadsLt : ∀ gs : List Gate, ∀ base u, u ∈ inBoundsReads gs base → u < base + gs.length - 1 := by
      intro gs; induction gs with
      | nil => intro base u hu; simp [inBoundsReads] at hu
      | cons g gs ih =>
        intro base u hu
        simp only [inBoundsReads, List.mem_append, List.mem_filter, decide_eq_true_eq] at hu
        rcases hu with ⟨_, hlt⟩ | htail
        · simp; omega
        · have := ih (base + 1) u htail
          cases gs with
          | nil => simp [inBoundsReads] at htail
          | cons _ _ => simp at this ⊢; omega
    have hcntPreWStar : (inBoundsReads pre 7).count wStar = 0 := by
      apply List.count_eq_zero.mpr; intro hm
      have := hpreReadsLt pre 7 wStar hm; omega
    have hcntSufWStar : 2 ≤ (inBoundsReads suf (wStar + 1)).count wStar := by
      have hbr : inBoundsReads C.gates 7 = inBoundsReads pre 7 ++ inBoundsReads suf (wStar + 1) := by
        conv_lhs => rw [hsplit]
        rw [inBoundsReads_append, hpreLen]
        have : 7 + kSplit = wStar + 1 := by omega
        rw [this]
      rw [hbr, List.count_append, hcntPreWStar] at hwGe2; omega
    have hmod : ∀ x y : Fin 7 → Bool, (∀ i, i ∉ S → x i = y i) → hW x = hW y → f x = f y := by
      intro x y hout hweq
      have hevx := hev x; have hevy := hev y
      change (evalWires C.gates (List.ofFn x)).getD C.output false = f x at hevx
      change (evalWires C.gates (List.ofFn y)).getD C.output false = f y at hevy
      rw [← hevx, ← hevy, houtEq14, hsplit, evalWires_append, evalWires_append]
      apply evalWires_agree_on_reads suf (evalWires pre (List.ofFn x)) (evalWires pre (List.ofFn y))
      · simp [evalWires_length]
      · exact hbnSuf
      · intro u hu
        have hWlen : (evalWires pre (List.ofFn x)).length = wStar + 1 := by
          rw [evalWires_length, List.length_ofFn, hpreLen]; omega
        rw [hWlen] at hu
        by_cases huw : u = wStar
        · subst huw; exact hweq
        · by_cases huLt : u < wStar
          · have hdisj : Disjoint (Lpre.getD u ∅) S :=
              hpoolPre.2 u wStar huLt (by rw [hLpreLen]; omega)
                (by rw [hLpreLen]; exact count_reads_ge_of_mem hu)
                (by rw [hLpreLen]; omega)
            exact hdepPre u x y (fun i hi => hout i (Finset.disjoint_left.mp hdisj hi))
          · have hWlenY : (evalWires pre (List.ofFn y)).length = wStar + 1 := by
              rw [evalWires_length, List.length_ofFn, hpreLen]; omega
            rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      · rw [evalWires_length, List.length_ofFn, hpreLen]; omega
    by_cases hS0 : S.card = 0
    · have hSempty : S = ∅ := Finset.card_eq_zero.mp hS0
      have hpoolSuf := disj_and_pool suf [] Lpre hbnSuf
        (fun u v huv hv hcu hcv => hpoolPre.2 u v huv hv (by simpa [List.append_nil] using hcu) (by simpa [List.append_nil] using hcv))
        (fun _ u hu hne => by
          rw [hLpreLen] at hu ⊢
          have huNeW : u ≠ wStar := by intro he; subst he; exact hne hSempty
          have hbr : inBoundsReads C.gates 7 = inBoundsReads pre 7 ++ inBoundsReads suf (wStar + 1) := by
            conv_lhs => rw [hsplit]
            rw [inBoundsReads_append, hpreLen]
            have : 7 + kSplit = wStar + 1 := by omega
            rw [this]
          have hle : (inBoundsReads suf (wStar + 1)).count u ≤ (inBoundsReads C.gates 7).count u := by
            rw [hbr, List.count_append]; omega
          have := hrest1 u (by omega) huNeW
          simp only [List.append_nil]; omega)
        (fun k hk => by
          rw [hLpreLen]
          have hsufLen0 : suf.length = 8 - kSplit := by simp [suf, hlen8]
          have hbr : inBoundsReads C.gates 7 =
              inBoundsReads (C.gates.take (kSplit + k + 1)) 7 ++ inBoundsReads (suf.drop (k + 1)) (wStar + 1 + k + 1) := by
            have hsp2 : C.gates = C.gates.take (kSplit + k + 1) ++ suf.drop (k + 1) := by
              simp only [suf, List.drop_drop]
              have : kSplit + (k + 1) = kSplit + k + 1 := by omega
              rw [this]; exact (List.take_append_drop _ C.gates).symm
            have htk : (C.gates.take (kSplit + k + 1)).length = kSplit + k + 1 := List.length_take_of_le (by omega)
            conv_lhs => rw [hsp2]
            rw [inBoundsReads_append, htk]
            have : 7 + (kSplit + k + 1) = wStar + 1 + k + 1 := by omega
            rw [this]
          have hle : (inBoundsReads (suf.drop (k + 1)) (wStar + 1 + k + 1)).count (wStar + 1 + k) ≤
              (inBoundsReads C.gates 7).count (wStar + 1 + k) := by
            rw [hbr, List.count_append]; omega
          have := hrest1 (wStar + 1 + k) (by omega) (by omega)
          simp only [List.append_nil]; omega)
      have hdisjAll : DisjRun C.gates initDep := by
        have hdisjApp : ∀ (g1 g2 : List Gate) (L : List (Finset (Fin 7))),
            DisjRun g1 L → DisjRun g2 (depWires g1 L) → DisjRun (g1 ++ g2) L := by
          intro g1; induction g1 with
          | nil => intro g2 L _ h2; exact h2
          | cons g0 g1 ih =>
            intro g2 L h1 h2; exact ⟨h1.1, ih g2 (L ++ [gateDep L g0]) h1.2 h2⟩
        rw [hsplit]; exact hdisjApp pre suf initDep hpoolPre.1 hpoolSuf.1
      have hinitU : ∀ j, UnateRO (initDep.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) := by
        intro j; by_cases hj : j < 7
        · have h1 : initDep.getD j ∅ = {⟨j, hj⟩} := getD_ofFn_lt (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ hj
          have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun x => x ⟨j, hj⟩) := by
            funext x; exact getD_ofFn_lt x false hj
          rw [h1, h2]; exact unateRO_var ⟨j, hj⟩
        · have h1 : initDep.getD j ∅ = ∅ := getD_ofFn_ge (fun i : Fin 7 => ({i} : Finset (Fin 7))) ∅ (by omega)
          have h2 : (fun x : Fin 7 → Bool => (List.ofFn x).getD j false) = (fun _ => false) := by
            funext x; exact getD_ofFn_ge x false (by omega)
          rw [h1, h2]; exact unateRO_const false
      have hUout := disjRun_unateRO C.gates initDep (fun x => List.ofFn x) hinitLen hok hdisjAll hinitU C.output
      have h2 : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := funext hev
      rw [h2] at hUout
      have houtUniv : (depWires C.gates initDep).getD C.output ∅ = Finset.univ := by
        ext i; simp only [Finset.mem_univ, iff_true]
        by_contra hni
        obtain ⟨_, hf0, hf1⟩ := f_negFlip i
        have heq := hUout.1 (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true)
          (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
        rw [hf0, hf1] at heq; cases heq
      rw [houtUniv] at hUout
      obtain ⟨_, p, hmon, hro⟩ := hUout
      have hpFalse : ∀ i : Fin 7, p i = false := by
        intro i; cases hpi : p i
        · rfl
        · exfalso; obtain ⟨_, hf0, hf1⟩ := f_negFlip i
          have hdom : ∀ j ∈ (Finset.univ : Finset (Fin 7)),
              bits7 (negFlipRow i) j = p j → Function.update (bits7 (negFlipRow i)) i true j = p j := by
            intro j _ hj; by_cases hji : j = i
            · subst hji; simp [hpi]
            · rwa [Function.update_of_ne hji]
          have := hmon (bits7 (negFlipRow i)) (Function.update (bits7 (negFlipRow i)) i true) hdom hf0
          rw [this] at hf1; cases hf1
      obtain ⟨hxW, hyW, hminW, hmaxW, hcardW⟩ := wit_props
      have hle1 := hro xWit yWit hxW hyW
        (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hminW i hi)
        (fun i _ hi => by rw [hpFalse i] at hi ⊢; exact hmaxW i hi)
      have hfeq : (Finset.univ.filter fun i : Fin 7 => xWit i = p i ∧ yWit i ≠ p i) =
          (Finset.univ.filter fun i : Fin 7 => xWit i = false ∧ yWit i ≠ false) := by
        ext i; simp [hpFalse i]
      rw [hfeq] at hle1; omega
    by_cases hS1 : S.card = 1
    · obtain ⟨iStar, hSeq⟩ := Finset.card_eq_one.mp hS1
      let L0 := initDepSkip iStar
      have hL0Len : L0.length = 7 := by simp [L0, initDepSkip]
      have hdepSub : ∀ (gs0 : List Gate) (A B : List (Finset (Fin 7))),
          A.length = B.length →
          (∀ j, A.getD j ∅ ⊆ (B.getD j ∅).erase iStar) →
          ∀ j, (depWires gs0 A).getD j ∅ ⊆ ((depWires gs0 B).getD j ∅).erase iStar := by
        intro gs0; induction gs0 with
        | nil => intro A B _ h j; exact h j
        | cons g0 gs0 ih =>
          intro A B hlen hsub
          apply ih (A ++ [gateDep A g0]) (B ++ [gateDep B g0]) (by simp [hlen])
          intro j
          rw [getD_snoc, getD_snoc, hlen]
          by_cases h1 : j < B.length
          · rw [if_pos h1, if_pos h1]; exact hsub j
          · rw [if_neg h1, if_neg h1]
            by_cases h2 : j = B.length
            · rw [if_pos h2, if_pos h2]
              rcases g0 with ⟨op, ins⟩
              cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [gateDep]
              · exact hsub a
              · exact ⟨(hsub a).trans (Finset.erase_subset_erase _ Finset.subset_union_left),
                  (hsub b).trans (Finset.erase_subset_erase _ Finset.subset_union_right)⟩
              · exact hsub a
              · exact ⟨(hsub a).trans (Finset.erase_subset_erase _ Finset.subset_union_left),
                  (hsub b).trans (Finset.erase_subset_erase _ Finset.subset_union_right)⟩
              · exact hsub a
              · exact hsub a
              · exact hsub a
            · rw [if_neg h2, if_neg h2]; simp
      have hL0sub : ∀ j, L0.getD j ∅ ⊆ (initDep.getD j ∅).erase iStar := by
        intro j
        by_cases hj : j < 7
        · unfold L0 initDepSkip initDep
          rw [getD_ofFn_lt _ ∅ hj, getD_ofFn_lt _ ∅ hj]
          by_cases hji : (⟨j, hj⟩ : Fin 7) = iStar
          · rw [if_pos hji]; simp
          · rw [if_neg hji]; intro x hx; simp at hx; subst hx; simp [hji]
        · unfold L0 initDepSkip initDep
          rw [getD_ofFn_ge _ ∅ (j := j) (by omega), getD_ofFn_ge _ ∅ (j := j) (by omega)]; simp
      let Lpre' := depWires pre L0
      have hLpre'Len : Lpre'.length = wStar + 1 := by
        simp only [Lpre', depWires_length, hL0Len, hpreLen]; omega
      have hWStarEmpty : Lpre'.getD wStar ∅ = ∅ := by
        have hsub := hdepSub pre L0 initDep (by simp [L0, initDepSkip, initDep]) hL0sub wStar
        change Lpre'.getD wStar ∅ ⊆ S.erase iStar at hsub
        rw [hSeq, Finset.erase_singleton] at hsub
        exact Finset.subset_empty.mp hsub
      have hpoolPre' := disj_and_pool pre suf L0 hbnPre
        (fun u v huv hv _ _ => by
          rw [hL0Len] at hv; unfold L0 initDepSkip
          rw [getD_ofFn_lt _ ∅ (by omega), getD_ofFn_lt _ ∅ hv]
          split_ifs <;> simp [Fin.ext_iff, Nat.ne_of_lt huv])
        (fun _ u hu _ => by
          rw [hL0Len] at hu ⊢; rw [← hsplit]; exact (hrest1 u (by omega) (by omega)).le)
        (fun k hk => by
          rw [hL0Len]
          have hle : (inBoundsReads (pre.drop (k + 1) ++ suf) (7 + k + 1)).count (7 + k) ≤
              (inBoundsReads C.gates 7).count (7 + k) := by
            have hsp2 : C.gates = pre.take (k + 1) ++ (pre.drop (k + 1) ++ suf) := by
              rw [← List.append_assoc, List.take_append_drop, ← hsplit]
            have htkLen : (pre.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
            have hbr : inBoundsReads C.gates 7 =
                inBoundsReads (pre.take (k + 1)) 7 ++ inBoundsReads (pre.drop (k + 1) ++ suf) (7 + (k + 1)) := by
              conv_lhs => rw [hsp2]
              rw [inBoundsReads_append, htkLen]
            rw [hbr, List.count_append]
            have : 7 + (k + 1) = 7 + k + 1 := by omega
            rw [this]; omega
          have := hrest1 (7 + k) (by omega) (by omega); omega)
      have hpoolSuf' := disj_and_pool suf [] Lpre' hbnSuf
        (fun u v huv hv hcu hcv => hpoolPre'.2 u v huv hv (by simpa [List.append_nil] using hcu) (by simpa [List.append_nil] using hcv))
        (fun _ u hu hne => by
          rw [hLpre'Len] at hu ⊢
          have huNeW : u ≠ wStar := by intro he; subst he; exact hne hWStarEmpty
          have hbr : inBoundsReads C.gates 7 = inBoundsReads pre 7 ++ inBoundsReads suf (wStar + 1) := by
            conv_lhs => rw [hsplit]
            rw [inBoundsReads_append, hpreLen]
            have : 7 + kSplit = wStar + 1 := by omega
            rw [this]
          have hle : (inBoundsReads suf (wStar + 1)).count u ≤ (inBoundsReads C.gates 7).count u := by
            rw [hbr, List.count_append]; omega
          have := hrest1 u (by omega) huNeW
          simp only [List.append_nil]; omega)
        (fun k hk => by
          rw [hLpre'Len]
          have hsufLen0 : suf.length = 8 - kSplit := by simp [suf, hlen8]
          have hbr : inBoundsReads C.gates 7 =
              inBoundsReads (C.gates.take (kSplit + k + 1)) 7 ++ inBoundsReads (suf.drop (k + 1)) (wStar + 1 + k + 1) := by
            have hsp2 : C.gates = C.gates.take (kSplit + k + 1) ++ suf.drop (k + 1) := by
              simp only [suf, List.drop_drop]
              have : kSplit + (k + 1) = kSplit + k + 1 := by omega
              rw [this]; exact (List.take_append_drop _ C.gates).symm
            have htk : (C.gates.take (kSplit + k + 1)).length = kSplit + k + 1 := List.length_take_of_le (by omega)
            conv_lhs => rw [hsp2]
            rw [inBoundsReads_append, htk]
            have : 7 + (kSplit + k + 1) = wStar + 1 + k + 1 := by omega
            rw [this]
          have hle : (inBoundsReads (suf.drop (k + 1)) (wStar + 1 + k + 1)).count (wStar + 1 + k) ≤
              (inBoundsReads C.gates 7).count (wStar + 1 + k) := by
            rw [hbr, List.count_append]; omega
          have := hrest1 (wStar + 1 + k) (by omega) (by omega)
          simp only [List.append_nil]; omega)
      have hdisjAll : DisjRun C.gates L0 := by
        have hdisjApp : ∀ (g1 g2 : List Gate) (L : List (Finset (Fin 7))),
            DisjRun g1 L → DisjRun g2 (depWires g1 L) → DisjRun (g1 ++ g2) L := by
          intro g1; induction g1 with
          | nil => intro g2 L _ h2; exact h2
          | cons g0 g1 ih =>
            intro g2 L h1 h2; exact ⟨h1.1, ih g2 (L ++ [gateDep L g0]) h1.2 h2⟩
        rw [hsplit]; exact hdisjApp pre suf L0 hpoolPre'.1 hpoolSuf'.1
      have hinitU : ∀ j, UnateRO (L0.getD j ∅) (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) := by
        intro j; by_cases hj : j < 7
        · unfold L0 initDepSkip; rw [getD_ofFn_lt _ ∅ hj]
          have hfn : (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) =
              (fun x => Function.update x iStar (resBit iStar) ⟨j, hj⟩) := by
            funext x; exact getD_ofFn_lt _ false hj
          rw [hfn]
          by_cases hji : (⟨j, hj⟩ : Fin 7) = iStar
          · rw [if_pos hji, hji]; simpa using unateRO_const (resBit iStar)
          · rw [if_neg hji]
            have hfn2 : (fun x : Fin 7 → Bool => Function.update x iStar (resBit iStar) ⟨j, hj⟩) = (fun x => x ⟨j, hj⟩) := by
              funext x; exact Function.update_of_ne hji _ _
            rw [hfn2]; exact unateRO_var ⟨j, hj⟩
        · have h1' : L0.getD j ∅ = ∅ := getD_ofFn_ge _ ∅ (j := j) (by omega)
          have h2' : (fun x : Fin 7 → Bool => (List.ofFn (Function.update x iStar (resBit iStar))).getD j false) = (fun _ => false) := by
            funext x; exact getD_ofFn_ge _ false (j := j) (by omega)
          rw [h1', h2']; exact unateRO_const false
      have hU := disjRun_unateRO C.gates L0 (fun x => List.ofFn (Function.update x iStar (resBit iStar)))
        (fun x => by simp [L0, initDepSkip]) hok hdisjAll hinitU C.output
      have heqG : (fun x : Fin 7 → Bool => (evalWires C.gates (List.ofFn (Function.update x iStar (resBit iStar)))).getD C.output false) =
          (fun x : Fin 7 → Bool => f (Function.update x iStar (resBit iStar))) := by
        funext x; exact hev (Function.update x iStar (resBit iStar))
      rw [heqG] at hU
      exact res_not_unateRO iStar hU
    by_cases hS6 : S.card ≤ 6
    · exact no_oneBitModule S (by omega) hS6 hW hdepW hmod
    · have hS7 : S.card = 7 := by
        have hle7 : S.card ≤ 7 := by
          calc S.card ≤ (Finset.univ : Finset (Fin 7)).card := Finset.card_le_univ S
            _ = 7 := by decide
        omega
      have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS7)
      have hdet : ∀ x y : Fin 7 → Bool, hW x = hW y → f x = f y := fun x y heq =>
        hmod x y (fun i hi => absurd (by rw [hSuniv]; exact Finset.mem_univ i) hi) heq
      let r0 := bits7 (negFlipRow 0)
      let r1 := Function.update r0 0 true
      obtain ⟨_, hfr0, hfr1⟩ := f_negFlip 0
      have hneW : hW r0 ≠ hW r1 := by intro he; have := hdet r0 r1 he; rw [hfr0, hfr1] at this; cases this
      cases hwr0 : hW r0
      · have hwr1 : hW r1 = true := by cases h1 : hW r1 <;> simp_all
        have hfeqNot : ∀ x : Fin 7 → Bool, f x = !hW x := by
          intro x; cases hwx : hW x
          · rw [hdet x r0 (by rw [hwx, hwr0]), hfr0]; rfl
          · rw [hdet x r1 (by rw [hwx, hwr1]), hfr1]; rfl
        by_cases hk6 : kSplit ≤ 6
        · let Cnot : Circuit := ⟨pre ++ [⟨GateOp.not, [wStar]⟩], wStar + 1⟩
          have hCnot : HasCircuitSize 7 f 7 := by
            refine ⟨Cnot, ?_, ?_, ?_⟩
            · intro g hg; simp only [Cnot, List.mem_append, List.mem_singleton] at hg
              rcases hg with h1 | rfl
              · exact hokPre g h1
              · exact ⟨by simp, by simp⟩
            · simp only [Circuit.size, Cnot, List.length_append, List.length_singleton, hpreLen]; omega
            · intro x
              change (evalWires (pre ++ [⟨GateOp.not, [wStar]⟩]) (List.ofFn x)).getD (wStar + 1) false = f x
              rw [evalWires_append]
              change (evalWires pre (List.ofFn x) ++ [_]).getD (wStar + 1) false = f x
              rw [getD_snoc, evalWires_length, List.length_ofFn, hpreLen]
              have hlenW : 7 + kSplit = wStar + 1 := by omega
              rw [hlenW, if_neg (by omega), if_pos rfl]
              simp only [GateOp.eval, List.map, List.headD_cons]
              rw [hfeqNot x]
          have := lower8 7 hCnot; omega
        · have hk7 : kSplit = 7 := by omega
          have hw13 : wStar = 13 := by omega
          have hsufLen : suf.length = 1 := by simp only [suf, List.length_drop, hlen8, hk7]
          rcases hsuf : suf with _ | ⟨gLast, tl⟩
          · rw [hsuf] at hsufLen; simp at hsufLen
          · have htl : tl = [] := by rw [hsuf] at hsufLen; simp at hsufLen; exact hsufLen
            subst htl
            rw [hsuf, hw13] at hcntSufWStar
            have hbnLast : isBin gLast = true ∨ isNot gLast = true := hbnSuf gLast (by rw [hsuf]; simp)
            have hpair13 : ∀ a b : Nat, 2 ≤ ([a, b].filter (· < 14)).count 13 → a = 13 ∧ b = 13 := by
              intro a b hc
              have ha13 : a = 13 := by
                by_contra hne
                have : ([a, b].filter (· < 14)).count 13 ≤ 1 := by
                  by_cases ha : a < 14 <;> by_cases hb : b < 14 <;> by_cases hb13 : b = 13 <;>
                    simp [ha, hb, hb13, beq_iff_eq, hne]
                omega
              have hb13 : b = 13 := by
                by_contra hne
                have : ([a, b].filter (· < 14)).count 13 ≤ 1 := by
                  by_cases ha : a < 14 <;> by_cases hb : b < 14 <;> by_cases ha13 : a = 13 <;>
                    simp [ha, hb, ha13, beq_iff_eq, hne]
                omega
              exact ⟨ha13, hb13⟩
            have hsingle13 : ∀ a : Nat, ([a].filter (· < 14)).count 13 ≤ 1 := by
              intro a; by_cases ha : a < 14 <;> by_cases ha13 : a = 13 <;> simp [ha, ha13, beq_iff_eq]
            have hgLast13 : (gLast.op = GateOp.and ∨ gLast.op = GateOp.or) ∧ gLast.inputs = [13, 13] := by
              have h14 : (13 : Nat) + 1 = 14 := rfl
              rw [h14] at hcntSufWStar
              rcases gLast with ⟨op, ins⟩
              cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, isNot] at hbnLast
              · simp only [inBoundsReads, usedIns, List.append_nil] at hcntSufWStar
                obtain ⟨rfl, rfl⟩ := hpair13 a b hcntSufWStar; exact ⟨Or.inl rfl, rfl⟩
              · simp only [inBoundsReads, usedIns, List.append_nil] at hcntSufWStar
                obtain ⟨rfl, rfl⟩ := hpair13 a b hcntSufWStar; exact ⟨Or.inr rfl, rfl⟩
              · simp [inBoundsReads, usedIns] at hcntSufWStar
              · simp only [inBoundsReads, usedIns, List.append_nil] at hcntSufWStar
                have := hsingle13 a; omega
              · simp only [inBoundsReads, usedIns, List.append_nil] at hcntSufWStar
                have := hsingle13 a; omega
              · simp only [inBoundsReads, usedIns, List.append_nil] at hcntSufWStar
                have := hsingle13 a; omega
            have hev0 := hev r0
            change (evalWires C.gates (List.ofFn r0)).getD C.output false = f r0 at hev0
            rw [houtEq14, hsplit, hsuf, evalWires_append] at hev0
            change (evalWires pre (List.ofFn r0) ++ [gLast.op.eval (gLast.inputs.map fun i => (evalWires pre (List.ofFn r0)).getD i false)]).getD 14 false = f r0 at hev0
            rw [getD_snoc, evalWires_length, List.length_ofFn, hpreLen, hk7] at hev0
            simp only [show ¬ (14 < 7 + 7) by omega, show (14 = 7 + 7) by omega, ↓reduceIte] at hev0
            rcases hgLast13 with ⟨hop, hins⟩
            rw [hins] at hev0
            have hwr0' : (evalWires pre (List.ofFn r0)).getD 13 false = false := by simpa [hW, hw13] using hwr0
            rcases hop with hop | hop <;> (rw [hop] at hev0; simp [GateOp.eval, r0, hfr0] at hwr0' hev0; simp [hwr0'] at hev0)
      · have hwr1 : hW r1 = false := by cases h1 : hW r1 <;> simp_all
        have hfeqId : ∀ x : Fin 7 → Bool, hW x = f x := by
          intro x; cases hwx : hW x
          · rw [hdet x r1 (by rw [hwx, hwr1]), hfr1]
          · rw [hdet x r0 (by rw [hwx, hwr0]), hfr0]
        let Cid : Circuit := ⟨pre, wStar⟩
        have hCid : HasCircuitSize 7 f 7 :=
          ⟨Cid, hokPre, by simp only [Circuit.size, Cid, hpreLen]; omega, hfeqId⟩
        have := lower8 7 hCid; omega


end PEqualNP.Outside.V_meta_96267__k9

theorem PEqualNP.Outside.V_meta_96267__k9 :
    PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695876830976346085209568577817367903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
    ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22695876830976346085209568577817367903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t :=
  ⟨⟨PEqualNP.Outside.V_meta_96267__k9.witC,
    PEqualNP.Outside.V_meta_96267__k9.witC_fanIn,
    PEqualNP.Outside.V_meta_96267__k9.witC_size,
    PEqualNP.Outside.V_meta_96267__k9.witC_eval⟩,
   PEqualNP.Outside.V_meta_96267__k9.lower9⟩