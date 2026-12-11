module

public import IwasawalibCFT.Tower

@[expose] public section

variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]

/-- **Iwasawa's theorem** on growth of class groups of `ℤₚ`-extension of number fields. This is an
alternative statement which depends only on the concepts in Mathlib. Note: the assumption
`∀ n, NumberField (Kn n)` can be derived from other assumptions, but we keep it here to avoid
`haveI` in the statement of the conclusion. -/
theorem NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow {L : Type*} [Field L]
    [Algebra K L] (Kn : ℕ → IntermediateField K L) [∀ n, NumberField (Kn n)]
    [∀ n, IsGalois K (Kn n)] [∀ n, IsCyclic Gal(Kn n/K)]
    (hle : ∀ n, Kn n ≤ Kn (n + 1)) (hfinrank : ∀ n, Module.finrank K (Kn n) = p ^ n) :
    ∃ (mu lambda : ℕ) (nu : ℤ) (N : ℕ), ∀ n > N,
      multiplicity p (NumberField.classNumber (Kn n)) = mu * p ^ n + lambda * n + nu := by
  let := NumberField.isGalois_towerUnion Kn
  obtain ⟨H⟩ := NumberField.nonempty_towerUnion_zpExtension Kn hle hfinrank
  exact NumberField.multiplicity_classNumber_eq_of_union_zpExtension Kn H hfinrank

/--
info: 'NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms NumberField.multiplicity_classNumber_eq_of_finrank_eq_pow

namespace IwasawaChallenge

/-!
The following definitions are based on
`https://github.com/TauCetiProject/TauCeti/blob/53445a2072f8b02edac1151bc367cc3c4a725463/TauCeti/FieldTheory/Galois/ZpExtension.lean`,
licensed under Apache 2.0.
-/

/-- A `ℤₚ`-extension is a Galois extension `L / K`, together with an isomorphism
of topological groups from `Gal(L/K)` to the additive group of `ℤ_[p]`. -/
structure ZpExtension (p : ℕ) [Fact p.Prime] (K L : Type*)
    [Field K] [Field L] [Algebra K L] where
  isGalois : IsGalois K L
  galEquiv : Gal(L/K) ≃ₜ* Multiplicative ℤ_[p]

namespace ZpExtension

variable {p : ℕ} [Fact p.Prime] {K L : Type*}
  [Field K] [Field L] [Algebra K L] (E : ZpExtension p K L)

/-- Reduction modulo `p ^ n` of the Galois group, via its identification with `ℤₚ`. -/
noncomputable def reductionHom (n : ℕ) : Gal(L/K) →* Multiplicative (ZMod (p ^ n)) :=
  ((PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative).comp
    E.galEquiv.toMonoidHom

/-- The `n`-th layer is the fixed field of the preimage of `p ^ n ℤₚ`,
i.e. the kernel of reduction modulo `p ^ n`. -/
noncomputable def layer (n : ℕ) : IntermediateField K L :=
  IntermediateField.fixedField (E.reductionHom n).ker

private theorem mem_ker_reductionHom (n : ℕ) (σ : Gal(L/K)) :
    σ ∈ (E.reductionHom n).ker ↔ (p : ℤ_[p]) ^ n ∣ (E.galEquiv σ).toAdd := by
  change PadicInt.toZModPow n (E.galEquiv σ).toAdd = 0 ↔ _
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

private theorem surjective_reductionHom (n : ℕ) :
    Function.Surjective (E.reductionHom n) := by
  have h : Function.Surjective
      (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative := by
    intro y
    obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n) y.toAdd
    exact ⟨Multiplicative.ofAdd x, by simp [hx]⟩
  exact h.comp E.galEquiv.surjective

private theorem isClosed_ker_reductionHom (n : ℕ) :
    IsClosed ((E.reductionHom n).ker : Set Gal(L/K)) := by
  have h : Continuous (fun σ : Gal(L/K) ↦ ‖(E.galEquiv σ).toAdd‖) :=
    continuous_norm.comp (continuous_toAdd.comp E.galEquiv.continuous)
  have hc : IsClosed ((fun σ : Gal(L/K) ↦ ‖(E.galEquiv σ).toAdd‖) ⁻¹'
      Set.Iic ((p : ℝ) ^ (-n : ℤ))) := isClosed_Iic.preimage h
  have hset : ((E.reductionHom n).ker : Set Gal(L/K)) =
      (fun σ : Gal(L/K) ↦ ‖(E.galEquiv σ).toAdd‖) ⁻¹' Set.Iic ((p : ℝ) ^ (-n : ℤ)) := by
    ext σ
    change σ ∈ (E.reductionHom n).ker ↔ ‖(E.galEquiv σ).toAdd‖ ≤ (p : ℝ) ^ (-n : ℤ)
    rw [E.mem_ker_reductionHom, PadicInt.norm_le_pow_iff_mem_span_pow,
      Ideal.mem_span_singleton]
  rw [hset]
  exact hc

/-- The fixing subgroup of the `n`-th layer is the kernel of reduction modulo `p ^ n`. -/
theorem fixingSubgroup_layer (n : ℕ) :
    (E.layer n).fixingSubgroup = (E.reductionHom n).ker := by
  let := E.isGalois
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨(E.reductionHom n).ker, E.isClosed_ker_reductionHom n⟩

/-- The `n`-th layer has degree `p ^ n` over `K`. -/
@[simp]
theorem finrank_layer (n : ℕ) : Module.finrank K (E.layer n) = p ^ n := by
  let := E.isGalois
  rw [IntermediateField.finrank_eq_fixingSubgroup_index, E.fixingSubgroup_layer,
    ← MonoidHom.comap_bot, Subgroup.index_comap_of_surjective _ (E.surjective_reductionHom n),
    Subgroup.index_bot, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

instance finiteDimensional_layer (n : ℕ) : FiniteDimensional K (E.layer n) := by
  apply FiniteDimensional.of_finrank_pos
  rw [E.finrank_layer]
  exact pow_pos (Fact.out : p.Prime).pos _

instance numberField_layer [NumberField K] (n : ℕ) : NumberField (E.layer n) :=
  NumberField.of_module_finite K (E.layer n)

/-- **Iwasawa's theorem** on the growth of the `p`-parts of class groups in a
`ℤₚ`-extension of number fields. -/
theorem multiplicity_classNumber_layer_eq [NumberField K] :
    ∃ (mu lambda : ℕ) (nu : ℤ) (N : ℕ), ∀ n > N,
      multiplicity p (NumberField.classNumber (E.layer n)) =
        mu * p ^ n + lambda * n + nu := by
  let := E.isGalois
  let H := MvZpExtension.ofContinuousMulEquiv₁ (ι := Unit) E.galEquiv
  gconvert H.multiplicity_classNumber_Kn_eq₁
  have := H.eq_Kn_of_finrank_eq _ (E.finrank_layer n)
  congr!

end ZpExtension

end IwasawaChallenge
