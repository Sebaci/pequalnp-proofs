import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_94760

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def evalWires (gs : List Gate) (x : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

private def gateDep {n : Nat} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  match g.op, g.inputs with
  | GateOp.not, a :: _ => L.getD a ∅
  | GateOp.not, [] => ∅
  | GateOp.and, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.and, [a] => L.getD a ∅
  | GateOp.or, [a, b] => L.getD a ∅ ∪ L.getD b ∅
  | GateOp.or, [a] => L.getD a ∅
  | _, _ => ∅

private def depWires {n : Nat} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun acc g => acc ++ [gateDep acc g]) L

private def initDep (n : Nat) : List (Finset (Fin n)) :=
  List.ofFn fun i : Fin n => {i}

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

private def DepOnly {n : Nat} (S : Finset (Fin n)) (u : (Fin n → Bool) → Bool) : Prop :=
  ∀ x y : Fin n → Bool, (∀ i ∈ S, x i = y i) → u x = u y

private lemma eval_gateDep_depOnly {n : Nat} (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (W : (Fin n → Bool) → List Bool),
      (∀ x, (W x).length = L.length) →
      (∀ g ∈ gs, isOk g) →
      (∀ j, DepOnly (L.getD j ∅) (fun x => (W x).getD j false)) →
      ∀ j, DepOnly ((depWires gs L).getD j ∅) (fun x => (evalWires gs (W x)).getD j false) := by
  induction gs with
  | nil => intro L W _ _ hD j; exact hD j
  | cons g gs ih =>
    intro L W hlen hok hD
    have hg := hok g (by simp)
    have hgs : ∀ g' ∈ gs, isOk g' := fun g' hg' => hok g' (by simp [hg'])
    apply ih (L ++ [gateDep L g])
      (fun x => W x ++ [g.op.eval (g.inputs.map fun i => (W x).getD i false)])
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

private def GoodCol {n : Nat} (L : List (Finset (Fin n))) (col : Fin n → Fin n) : Prop :=
  ∀ j, ∀ u ∈ L.getD j ∅, ∀ v ∈ L.getD j ∅, col u = col v

private lemma recolor_card {n : Nat} (col : Fin n → Fin n) (ca cb : Fin n) :
    (Finset.univ.image col).card ≤
      (Finset.univ.image (fun i => if col i = cb then ca else col i)).card + 1 := by
  let col' : Fin n → Fin n := fun i => if col i = cb then ca else col i
  have hsub : Finset.univ.image col ⊆ insert cb (Finset.univ.image col') := by
    intro c hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    by_cases h : col i = cb
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [col', h]⟩))
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma goodCol_snoc {n : Nat} {L : List (Finset (Fin n))} {S : Finset (Fin n)} {col : Fin n → Fin n}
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

private lemma goodCol_step_same {n : Nat} {L : List (Finset (Fin n))} {col : Fin n → Fin n} {g : Gate}
    (hL : GoodCol L col) (hb : isBin g = false) : GoodCol (L ++ [gateDep L g]) col := by
  apply goodCol_snoc hL
  rcases g with ⟨op, ins⟩
  cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin, gateDep] at hb ⊢
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a
  · exact hL a

private lemma coloring_bound {n : Nat} (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (col : Fin n → Fin n),
      GoodCol L col →
      ∃ col' : Fin n → Fin n,
        GoodCol (depWires gs L) col' ∧
        (Finset.univ.image col).card ≤ (Finset.univ.image col').card + countBin gs := by
  induction gs with
  | nil =>
    intro L col hL
    exact ⟨col, hL, by simp [countBin]⟩
  | cons g gs ih =>
    intro L col hL
    cases hbin : isBin g
    · have hgood1 := goodCol_step_same hL hbin
      obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
      refine ⟨col', hgc', ?_⟩
      simp only [countBin, hbin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hbd'
    · rcases g with ⟨op, ins⟩
      have hcases : (op = GateOp.and ∨ op = GateOp.or) ∧ ∃ a b, ins = [a, b] := by
        cases op <;> rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp [isBin] at hbin ⊢
      obtain ⟨hop, a, b, rfl⟩ := hcases
      have hdep_eq : gateDep L ⟨op, [a, b]⟩ = L.getD a ∅ ∪ L.getD b ∅ := by
        rcases hop with rfl | rfl <;> rfl
      by_cases hneA : (L.getD a ∅).Nonempty
      · by_cases hneB : (L.getD b ∅).Nonempty
        · obtain ⟨ua, hua⟩ := hneA
          obtain ⟨ub, hub⟩ := hneB
          let col1 : Fin n → Fin n := fun i => if col i = col ub then col ua else col i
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
          obtain ⟨col', hgc', hbd'⟩ := ih _ col1 hgood1
          have hrc : (Finset.univ.image col).card ≤ (Finset.univ.image col1).card + 1 :=
            recolor_card col (col ua) (col ub)
          refine ⟨col', hgc', ?_⟩
          simp only [countBin, hbin, ↓reduceIte]; omega
        · have hBe : L.getD b ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneB
          have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
            rw [hdep_eq, hBe, Finset.union_empty]; exact goodCol_snoc hL (hL a)
          obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
          refine ⟨col', hgc', ?_⟩
          simp only [countBin, hbin, ↓reduceIte]; omega
      · have hAe : L.getD a ∅ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hneA
        have hgood1 : GoodCol (L ++ [gateDep L ⟨op, [a, b]⟩]) col := by
          rw [hdep_eq, hAe, Finset.empty_union]; exact goodCol_snoc hL (hL b)
        obtain ⟨col', hgc', hbd'⟩ := ih _ col hgood1
        refine ⟨col', hgc', ?_⟩
        simp only [countBin, hbin, ↓reduceIte]; omega

private lemma card_not_le_countNot (gs : List Gate) (s : Finset Nat)
    (hs : ∀ k ∈ s, ∃ g : Gate, gs[k]? = some g ∧ g.op = GateOp.not) :
    s.card ≤ countNot gs := by
  induction gs generalizing s with
  | nil =>
    have hem : s = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk; obtain ⟨g, hg, _⟩ := hs k hk; simp at hg
    rw [hem]; simp [countNot]
  | cons g0 gs ih =>
    let sTail : Finset Nat := (s.erase 0).image (fun k => k - 1)
    have hsTail : ∀ k ∈ sTail, ∃ g : Gate, gs[k]? = some g ∧ g.op = GateOp.not := by
      intro k hk
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hm0, hms⟩ := Finset.mem_erase.mp hm
      obtain ⟨g, hg, hop⟩ := hs m hms
      cases m with
      | zero => exact absurd rfl hm0
      | succ m' => exact ⟨g, by simpa using hg, hop⟩
    have hih := ih sTail hsTail
    have hcardEq : sTail.card = (s.erase 0).card := by
      apply Finset.card_image_of_injOn
      intro a ha b hb hab
      dsimp only at hab
      have ha0 : a ≠ 0 := (Finset.mem_erase.mp ha).1
      have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
      omega
    simp only [countNot]
    by_cases h0 : 0 ∈ s
    · obtain ⟨g, hg, hop⟩ := hs 0 h0
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
      have hnot0 : isNot g0 = true := by rw [hg]; simp [isNot, hop]
      have her : s.card = (s.erase 0).card + 1 := (Finset.card_erase_add_one h0).symm
      rw [hnot0]; simp; omega
    · have her : s.erase 0 = s := Finset.erase_eq_of_notMem h0
      rw [her] at hcardEq
      have hsLe : s.card ≤ countNot gs := by omega
      cases isNot g0 <;> simp <;> omega

private lemma main_proof (n : Nat) (f : (Fin n → Bool) → Bool) (C : Circuit) (t : Nat)
    (hess : ∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i)))
    (hfan : FanInTwo C)
    (hev : ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x)
    (hnot : ∃ s : Finset Nat, s.card = t ∧ ∀ k ∈ s, ∃ g : Gate, C.gates[k]? = some g ∧ g.op = GateOp.not) :
    n - 1 + t ≤ C.size := by
  obtain ⟨s, hscard, hs⟩ := hnot
  have htLe : t ≤ countNot C.gates := by
    rw [← hscard]; exact card_not_le_countNot C.gates s hs
  have hsum := countBin_add_countNot C.gates
  by_cases hn0 : n = 0
  · subst hn0; unfold Circuit.size; omega
  · have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
    have hinitLen : ∀ x : Fin n → Bool, (List.ofFn x).length = (initDep n).length := by
      intro x; simp [initDep]
    have hdepOut : DepOnly ((depWires C.gates (initDep n)).getD C.output ∅) f := by
      have h1 := eval_gateDep_depOnly C.gates (initDep n) (fun x => List.ofFn x) hinitLen hfan
        (fun j x y hxy => by
          dsimp only
          by_cases hj : j < n
          · rw [getD_ofFn_lt x false hj, getD_ofFn_lt y false hj]
            unfold initDep at hxy
            rw [getD_ofFn_lt (fun i : Fin n => ({i} : Finset (Fin n))) ∅ hj] at hxy
            exact hxy ⟨j, hj⟩ (by simp)
          · rw [getD_ofFn_ge x false (j := j) (by omega), getD_ofFn_ge y false (j := j) (by omega)])
        C.output
      have h2 : (fun x : Fin n → Bool => (evalWires C.gates (List.ofFn x)).getD C.output false) = f := by
        funext x; exact hev x
      rwa [h2] at h1
    have houtUniv : (depWires C.gates (initDep n)).getD C.output ∅ = Finset.univ := by
      ext i; simp only [Finset.mem_univ, iff_true]
      by_contra hni
      obtain ⟨x, hx⟩ := hess i
      have heq := hdepOut x (Function.update x i (!x i))
        (fun k hk => by rw [Function.update_of_ne (fun (he : k = i) => by subst he; exact hni hk)])
      exact hx heq
    have hinitCol : GoodCol (initDep n) id := by
      intro j u hu v hv
      unfold initDep at hu hv
      by_cases hj : j < n
      · rw [getD_ofFn_lt (fun i : Fin n => ({i} : Finset (Fin n))) ∅ hj] at hu hv
        simp only [Finset.mem_singleton] at hu hv; rw [hu, hv]
      · rw [getD_ofFn_ge (fun i : Fin n => ({i} : Finset (Fin n))) ∅ (j := j) (by omega)] at hu; simp at hu
    obtain ⟨col', hgc', hbd'⟩ := coloring_bound C.gates (initDep n) id hinitCol
    let z0 : Fin n := ⟨0, hnPos⟩
    have hcolCard1 : (Finset.univ.image col').card = 1 := by
      have hconst : ∀ i : Fin n, col' i = col' z0 := fun i =>
        hgc' C.output i (by rw [houtUniv]; exact Finset.mem_univ _) z0 (by rw [houtUniv]; exact Finset.mem_univ _)
      have himg : Finset.univ.image col' = {col' z0} := by
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩; exact hconst i
        · rintro rfl; exact ⟨z0, rfl⟩
      rw [himg]; simp
    have hinitCard : (Finset.univ.image (id : Fin n → Fin n)).card = n := by
      rw [Finset.image_id, Finset.card_univ, Fintype.card_fin]
    unfold Circuit.size
    omega

end PEqualNP.Outside.L_meta_94760

theorem PEqualNP.Outside.L_meta_94760 :
    ∀ (n : ℕ) (f : (Fin n → Bool) → Bool) (C : PEqualNP.CircuitLowerBounds.Circuit) (t : ℕ), (∀ i : Fin n, ∃ x : Fin n → Bool, f x ≠ f (Function.update x i (!x i))) → PEqualNP.MetaComplexity.FanInTwo C → (∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x) → (∃ s : Finset ℕ, s.card = t ∧ ∀ k ∈ s, ∃ g : PEqualNP.CircuitLowerBounds.Gate, C.gates[k]? = some g ∧ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) → n - 1 + t ≤ C.size :=
  PEqualNP.Outside.L_meta_94760.main_proof
