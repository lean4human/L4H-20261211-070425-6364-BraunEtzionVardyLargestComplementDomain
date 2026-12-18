import Mathlib
import Target

private lemma BEV6364.prime5 : Nat.Prime 5 := by norm_num
private lemma BEV6364.no_sq_two : ∀ x : ZMod 5, x * x ≠ 2 := by decide
private lemma BEV6364.one_add_four : (1 : ZMod 5) + 2 * 2 = 0 := by decide
private lemma BEV6364.one_ne_zero : (1 : ZMod 5) ≠ 0 := by decide

private abbrev BEV6364.V := Fin 2 → ZMod 5
private abbrev BEV6364.P := Submodule (ZMod 5) BEV6364.V

private def BEV6364.T : BEV6364.V ≃ₗ[ZMod 5] BEV6364.V where
  toFun v := ![2 * v 1, v 0]
  invFun v := ![v 1, 3 * v 0]
  map_add' u v := by
    funext i
    fin_cases i <;> simp [mul_add]
  map_smul' c v := by
    funext i
    fin_cases i <;> simp [mul_left_comm]
  left_inv v := by
    funext i
    fin_cases i
    · simp
    · change (3 : ZMod 5) * (2 * v 1) = v 1
      have h : (3 : ZMod 5) * 2 = 1 := by decide
      rw [← mul_assoc, h, one_mul]
  right_inv v := by
    funext i
    fin_cases i
    · change (2 : ZMod 5) * (3 * v 0) = v 0
      have h : (2 : ZMod 5) * 3 = 1 := by decide
      rw [← mul_assoc, h, one_mul]
    · simp

private lemma BEV6364.T_T (v : BEV6364.V) :
    BEV6364.T (BEV6364.T v) = (2 : ZMod 5) • v := by
  funext i
  fin_cases i <;> simp [BEV6364.T]

private lemma BEV6364.map_T_map_T (X : BEV6364.P) :
    (X.map BEV6364.T.toLinearMap).map BEV6364.T.toLinearMap = X := by
  ext v
  simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    rw [BEV6364.T_T]
    exact X.smul_mem 2 hu
  · intro hv
    refine ⟨BEV6364.T ((3 : ZMod 5) • v), ⟨(3 : ZMod 5) • v, X.smul_mem 3 hv, rfl⟩, ?_⟩
    rw [BEV6364.T_T, smul_smul]
    have h : (2 : ZMod 5) * 3 = 1 := by decide
    rw [h, one_smul]

private lemma BEV6364.finrank_V :
    @Module.finrank (ZMod 5) BEV6364.V _ _ _ = 2 := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  simp [BEV6364.V]

private lemma BEV6364.finrank_map_T (X : BEV6364.P) :
    Module.finrank (ZMod 5) ↥(X.map BEV6364.T.toLinearMap) =
      Module.finrank (ZMod 5) ↥X := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  exact (Submodule.equivMapOfInjective BEV6364.T.toLinearMap BEV6364.T.injective X).symm.finrank_eq

private lemma BEV6364.finrank_eq_one_of_ne (X : BEV6364.P) (h0 : X ≠ ⊥) (h1 : X ≠ ⊤) :
    Module.finrank (ZMod 5) ↥X = 1 := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  have hle : Module.finrank (ZMod 5) ↥X ≤ 2 := by
    simpa [BEV6364.finrank_V] using Submodule.finrank_le X
  have hne0 : Module.finrank (ZMod 5) ↥X ≠ 0 := by
    intro hz
    exact h0 ((Submodule.finrank_eq_zero).mp hz)
  have hne2 : Module.finrank (ZMod 5) ↥X ≠ 2 := by
    intro h2
    have htop : X = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [h2, BEV6364.finrank_V])
    exact h1 htop
  omega

private lemma BEV6364.no_eigenvector (v : BEV6364.V) (hv : v ≠ 0) (c : ZMod 5) :
    BEV6364.T v ≠ c • v := by
  intro h
  have h0 : 2 * v 1 = c * v 0 := by
    simpa [BEV6364.T] using congrFun h 0
  have h1 : v 0 = c * v 1 := by
    simpa [BEV6364.T] using congrFun h 1
  by_cases hv1 : v 1 = 0
  · apply hv
    funext i
    fin_cases i
    · simp [h1, hv1]
    · exact hv1
  · have hsq : (c * c - 2) * v 1 = 0 := by
      have h2 : c * (c * v 1) = 2 * v 1 := by rw [← h1, ← h0]
      linear_combination h2
    haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
    have hc : c * c - 2 = 0 := (mul_eq_zero.mp hsq).resolve_right hv1
    have hc2 : c * c = 2 := sub_eq_zero.mp hc
    exact BEV6364.no_sq_two c hc2

private lemma BEV6364.map_T_ne_self (X : BEV6364.P) (h0 : X ≠ ⊥) (h1 : X ≠ ⊤) :
    X.map BEV6364.T.toLinearMap ≠ X := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  intro hEq
  obtain ⟨v, hvX, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
  have hspan_le : Submodule.span (ZMod 5) {v} ≤ X := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvX)
  have hspan_ne_bot : Submodule.span (ZMod 5) {v} ≠ ⊥ := by
    intro hb
    apply hv0
    have : v ∈ (⊥ : BEV6364.P) := hb ▸ Submodule.subset_span (Set.mem_singleton v)
    simpa using this
  have hfr_X : Module.finrank (ZMod 5) ↥X = 1 := BEV6364.finrank_eq_one_of_ne X h0 h1
  have hfr_span : Module.finrank (ZMod 5) ↥(Submodule.span (ZMod 5) {v}) = 1 := by
    have hle := Submodule.finrank_mono hspan_le
    have hne0 : Module.finrank (ZMod 5) ↥(Submodule.span (ZMod 5) {v}) ≠ 0 := by
      intro hz
      exact hspan_ne_bot ((Submodule.finrank_eq_zero).mp hz)
    omega
  have hspan_eq : Submodule.span (ZMod 5) {v} = X :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hfr_span, hfr_X])
  have hTv : BEV6364.T v ∈ Submodule.span (ZMod 5) {v} := by
    rw [hspan_eq, ← hEq]
    exact ⟨v, hvX, rfl⟩
  rw [Submodule.mem_span_singleton] at hTv
  obtain ⟨c, hc⟩ := hTv
  exact BEV6364.no_eigenvector v hv0 c hc.symm

private lemma BEV6364.inf_eq_bot_of_finrank_one (X Y : BEV6364.P)
    (hX : Module.finrank (ZMod 5) ↥X = 1) (hY : Module.finrank (ZMod 5) ↥Y = 1)
    (hne : X ≠ Y) : X ⊓ Y = ⊥ := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  have hleX : Module.finrank (ZMod 5) ↥(X ⊓ Y) ≤ 1 := by
    calc Module.finrank (ZMod 5) ↥(X ⊓ Y) ≤ Module.finrank (ZMod 5) ↥X :=
          Submodule.finrank_mono inf_le_left
      _ = 1 := hX
  have hne1 : Module.finrank (ZMod 5) ↥(X ⊓ Y) ≠ 1 := by
    intro h1
    have h1X : X ⊓ Y = X := Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [h1, hX])
    have h1Y : X ⊓ Y = Y := Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [h1, hY])
    exact hne (h1X.symm.trans h1Y)
  have h0 : Module.finrank (ZMod 5) ↥(X ⊓ Y) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp h0

private lemma BEV6364.sup_eq_top_of_finrank_one (X Y : BEV6364.P)
    (hX : Module.finrank (ZMod 5) ↥X = 1) (hY : Module.finrank (ZMod 5) ↥Y = 1)
    (hne : X ≠ Y) : X ⊔ Y = ⊤ := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  have hinf : X ⊓ Y = ⊥ := BEV6364.inf_eq_bot_of_finrank_one X Y hX hY hne
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq X Y
  rw [hX, hY, hinf, finrank_bot] at hsum
  exact Submodule.eq_top_of_finrank_eq (by rw [BEV6364.finrank_V]; omega)

private noncomputable def BEV6364.g (X : BEV6364.P) : BEV6364.P :=
  if X = ⊥ then ⊤
  else if X = ⊤ then ⊥
  else X.map BEV6364.T.toLinearMap

private lemma BEV6364.bot_ne_top : (⊥ : BEV6364.P) ≠ ⊤ := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  intro h
  have h0 := congrArg (fun S : BEV6364.P => Module.finrank (ZMod 5) ↥S) h
  simp [BEV6364.finrank_V] at h0

private lemma BEV6364.g_g (X : BEV6364.P) : BEV6364.g (BEV6364.g X) = X := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  have hbt := BEV6364.bot_ne_top
  by_cases h0 : X = ⊥
  · simp [BEV6364.g, h0, hbt.symm]
  · by_cases h1 : X = ⊤
    · simp [BEV6364.g, h0, h1, hbt]
    · have hm0 : X.map BEV6364.T.toLinearMap ≠ ⊥ := by
        intro hb
        have hfr := BEV6364.finrank_map_T X
        rw [hb, finrank_bot] at hfr
        have hX := BEV6364.finrank_eq_one_of_ne X h0 h1
        omega
      have hm1 : X.map BEV6364.T.toLinearMap ≠ ⊤ := by
        intro ht
        haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
        have hfr := BEV6364.finrank_map_T X
        rw [ht, finrank_top, BEV6364.finrank_V] at hfr
        have hX := BEV6364.finrank_eq_one_of_ne X h0 h1
        omega
      simp only [BEV6364.g, h0, h1, hm0, hm1, ↓reduceIte]
      exact BEV6364.map_T_map_T X

private lemma BEV6364.g_bot : BEV6364.g ⊥ = ⊤ := by simp [BEV6364.g]
private lemma BEV6364.g_top : BEV6364.g ⊤ = ⊥ := by simp [BEV6364.g, BEV6364.bot_ne_top.symm]

private lemma BEV6364.finrank_g (X : BEV6364.P) :
    Module.finrank (ZMod 5) ↥(BEV6364.g X) = 2 - Module.finrank (ZMod 5) ↥X := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  by_cases h0 : X = ⊥
  · subst h0
    rw [BEV6364.g_bot, finrank_top, finrank_bot, BEV6364.finrank_V]
  · by_cases h1 : X = ⊤
    · subst h1
      rw [BEV6364.g_top, finrank_top, finrank_bot, BEV6364.finrank_V]
    · have hg : BEV6364.g X = X.map BEV6364.T.toLinearMap := by simp [BEV6364.g, h0, h1]
      rw [hg, BEV6364.finrank_map_T, BEV6364.finrank_eq_one_of_ne X h0 h1]

private lemma BEV6364.g_compl (X : BEV6364.P) :
    X ⊓ BEV6364.g X = ⊥ ∧ X ⊔ BEV6364.g X = ⊤ := by
  by_cases h0 : X = ⊥
  · simp [BEV6364.g, h0]
  · by_cases h1 : X = ⊤
    · simp [BEV6364.g, h0, h1]
    · simp only [BEV6364.g, h0, h1, ↓reduceIte]
      have hX := BEV6364.finrank_eq_one_of_ne X h0 h1
      have hTX : Module.finrank (ZMod 5) ↥(X.map BEV6364.T.toLinearMap) = 1 := by
        rw [BEV6364.finrank_map_T, hX]
      have hne : X ≠ X.map BEV6364.T.toLinearMap := (BEV6364.map_T_ne_self X h0 h1).symm
      exact ⟨BEV6364.inf_eq_bot_of_finrank_one X _ hX hTX hne,
             BEV6364.sup_eq_top_of_finrank_one X _ hX hTX hne⟩

private lemma BEV6364.dist_g (X Y : BEV6364.P) :
    (Module.finrank (ZMod 5) ↥X : ℤ) + (Module.finrank (ZMod 5) ↥Y : ℤ) -
      2 * (Module.finrank (ZMod 5) ↥(X ⊓ Y) : ℤ) =
    (Module.finrank (ZMod 5) ↥(BEV6364.g X) : ℤ) + (Module.finrank (ZMod 5) ↥(BEV6364.g Y) : ℤ) -
      2 * (Module.finrank (ZMod 5) ↥(BEV6364.g X ⊓ BEV6364.g Y) : ℤ) := by
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  by_cases hXY : X = Y
  · subst hXY
    rw [inf_idem, inf_idem]
    ring
  · by_cases hX0 : X = ⊥
    · subst hX0
      rw [BEV6364.g_bot, bot_inf_eq, top_inf_eq, finrank_bot, finrank_top, BEV6364.finrank_V, BEV6364.finrank_g]
      have hle : Module.finrank (ZMod 5) ↥Y ≤ 2 := by
        simpa [BEV6364.finrank_V] using Submodule.finrank_le Y
      omega
    · by_cases hX1 : X = ⊤
      · subst hX1
        rw [BEV6364.g_top, top_inf_eq, bot_inf_eq, finrank_top, finrank_bot, BEV6364.finrank_V, BEV6364.finrank_g]
        have hle : Module.finrank (ZMod 5) ↥Y ≤ 2 := by
          simpa [BEV6364.finrank_V] using Submodule.finrank_le Y
        omega
      · by_cases hY0 : Y = ⊥
        · subst hY0
          rw [BEV6364.g_bot, inf_bot_eq, inf_top_eq, finrank_bot, finrank_top, BEV6364.finrank_V, BEV6364.finrank_g]
          have hle : Module.finrank (ZMod 5) ↥X ≤ 2 := by
            simpa [BEV6364.finrank_V] using Submodule.finrank_le X
          omega
        · by_cases hY1 : Y = ⊤
          · subst hY1
            rw [BEV6364.g_top, inf_top_eq, inf_bot_eq, finrank_top, finrank_bot, BEV6364.finrank_V, BEV6364.finrank_g]
            have hle : Module.finrank (ZMod 5) ↥X ≤ 2 := by
              simpa [BEV6364.finrank_V] using Submodule.finrank_le X
            omega
          · have hX := BEV6364.finrank_eq_one_of_ne X hX0 hX1
            have hY := BEV6364.finrank_eq_one_of_ne Y hY0 hY1
            have hgX : Module.finrank (ZMod 5) ↥(BEV6364.g X) = 1 := by
              rw [BEV6364.finrank_g, hX]
            have hgY : Module.finrank (ZMod 5) ↥(BEV6364.g Y) = 1 := by
              rw [BEV6364.finrank_g, hY]
            have hgne : BEV6364.g X ≠ BEV6364.g Y := by
              intro heq
              have := congrArg BEV6364.g heq
              rw [BEV6364.g_g, BEV6364.g_g] at this
              exact hXY this
            have hinf1 := BEV6364.inf_eq_bot_of_finrank_one X Y hX hY hXY
            have hinf2 := BEV6364.inf_eq_bot_of_finrank_one _ _ hgX hgY hgne
            rw [hX, hY, hgX, hgY, hinf1, hinf2, finrank_bot]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  haveI : Fact (Nat.Prime 5) := ⟨BEV6364.prime5⟩
  have h5 := hprop (ZMod 5) 2
  dsimp only at h5
  obtain ⟨_, hmax⟩ := h5
  let U : Set BEV6364.P := Set.univ
  let f : ↥U → ↥U := fun X => ⟨BEV6364.g X.val, trivial⟩
  have hf_comp :
      (∀ X : ↥U, X.val ⊓ (f X).val = ⊥ ∧ X.val ⊔ (f X).val = ⊤) ∧
      (∀ k : ℕ, k ≤ 2 →
        Set.BijOn f {X : ↥U | Module.finrank (ZMod 5) ↥X.val = k}
                    {X : ↥U | Module.finrank (ZMod 5) ↥X.val = 2 - k}) ∧
      (∀ X : ↥U, f (f X) = X) ∧
      (∀ X Y : ↥U,
        (Module.finrank (ZMod 5) ↥X.val : ℤ) + (Module.finrank (ZMod 5) ↥Y.val : ℤ) -
          2 * (Module.finrank (ZMod 5) ↥(X.val ⊓ Y.val) : ℤ) =
        (Module.finrank (ZMod 5) ↥(f X).val : ℤ) + (Module.finrank (ZMod 5) ↥(f Y).val : ℤ) -
          2 * (Module.finrank (ZMod 5) ↥((f X).val ⊓ (f Y).val) : ℤ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      exact BEV6364.g_compl X.val
    · intro k hk
      refine ⟨?_, ?_, ?_⟩
      · intro X hX
        change Module.finrank (ZMod 5) ↥(BEV6364.g X.val) = 2 - k
        rw [BEV6364.finrank_g, hX]
      · intro X _ Y _ hXY
        have h1 : f (f X) = f (f Y) := congrArg f hXY
        have hff : ∀ Z : ↥U, f (f Z) = Z := fun Z => Subtype.ext (BEV6364.g_g Z.val)
        simpa [hff] using h1
      · intro Y hY
        refine ⟨f Y, ?_, Subtype.ext (BEV6364.g_g Y.val)⟩
        change Module.finrank (ZMod 5) ↥(BEV6364.g Y.val) = k
        rw [BEV6364.finrank_g]
        change Module.finrank (ZMod 5) ↥Y.val = 2 - k at hY
        omega
    · intro X
      exact Subtype.ext (BEV6364.g_g X.val)
    · intro X Y
      exact BEV6364.dist_g X.val Y.val
  have hcard_le := hmax U f hf_comp
  let v0 : BEV6364.V := ![(1 : ZMod 5), 2]
  let L0 : BEV6364.P := Submodule.span (ZMod 5) {v0}
  have hL0_not_mem : L0 ∉ {X : BEV6364.P | ∀ y : BEV6364.V, y ∈ X →
      (∀ x : BEV6364.V, x ∈ X → Finset.sum Finset.univ (fun i : Fin 2 => x i * y i) = 0) →
      y = 0} := by
    intro hmem
    have hv0_mem : v0 ∈ L0 := Submodule.subset_span (Set.mem_singleton v0)
    have hv0_orth : ∀ x : BEV6364.V, x ∈ L0 →
        Finset.sum Finset.univ (fun i : Fin 2 => x i * v0 i) = 0 := by
      intro x hx
      rw [Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx
      simp [Fin.sum_univ_two, v0]
      have h5 := BEV6364.one_add_four
      calc c + c * 2 * 2 = c * (1 + 2 * 2) := by ring
        _ = c * 0 := by rw [h5]
        _ = 0 := mul_zero c
    have hv0_zero : v0 = 0 := hmem v0 hv0_mem hv0_orth
    have h10 : (1 : ZMod 5) = 0 := by simpa [v0] using congrFun hv0_zero 0
    exact BEV6364.one_ne_zero h10
  haveI : Finite BEV6364.P := Finite.of_injective (SetLike.coe : BEV6364.P → Set BEV6364.V) SetLike.coe_injective
  have hssub : {X : BEV6364.P | ∀ y : BEV6364.V, y ∈ X →
      (∀ x : BEV6364.V, x ∈ X → Finset.sum Finset.univ (fun i : Fin 2 => x i * y i) = 0) →
      y = 0} ⊂ U := by
    refine ⟨Set.subset_univ _, ?_⟩
    intro hsub
    exact hL0_not_mem (hsub trivial)
  have hlt : Nat.card ↥{X : BEV6364.P | ∀ y : BEV6364.V, y ∈ X →
      (∀ x : BEV6364.V, x ∈ X → Finset.sum Finset.univ (fun i : Fin 2 => x i * y i) = 0) →
      y = 0} < Nat.card ↥U := by
    simpa [Set.ncard_def] using Set.ncard_lt_ncard hssub (Set.toFinite U)
  exact (not_le_of_gt hlt) hcard_le
