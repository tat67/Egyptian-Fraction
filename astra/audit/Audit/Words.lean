import Audit.Scratch
open Finset SemiprimeEgypt
namespace Audit.Exec

variable {a x y b z f w : ℤ} {p q n : ℕ} {S : SetN}

/-- Standard prefix-sum estimate, usable at every partial reduction. -/
theorem bounded_total (l : List ℤ) (hn : l.length ≤ n) (hb : 0 ≤ b)
    (h : ∀ u ∈ l, |u| ≤ b) : |l.sum| ≤ (n:ℤ)*b := by
  have hm : |l.sum| ≤ (l.length:ℤ)*b := by
    induction l with
    | nil => simp
    | cons i l ih =>
      have hh := ih (by simp only [List.length_cons] at hn; omega)
        (fun u hu => h u (List.mem_cons_of_mem _ hu))
      rw [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact (abs_add_le _ _).trans (by rw [add_comm _ b]; exact add_le_add (h _ List.mem_cons_self) hh)
  exact hm.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hb)

theorem upper_word (d : ℕ) : 0 ≤ (upper d : ℤ) ∧ (upper d:ℤ) ≤ unitZ+1 := by
  have hx : upper d ≤ U+1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  unfold unitZ
  omega

theorem debt_word (hc : S.card ≤ 48) : |need S| ≤ 48 * unitZ := by
  have he : (∑ d ∈ S, (upper d:ℤ)) ≤ (S.card:ℤ)*(unitZ+1) := by
    simpa [nsmul_eq_mul] using sum_le_card_nsmul S (fun d => (upper d:ℤ)) (unitZ+1)
      (fun d _ => (upper_word d).2)
  have hn : (0:ℤ) ≤ ∑ d ∈ S, (upper d:ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  rw [need,abs_le]
  unfold unitZ U at *
  omega

theorem priced_word (hr : a ∈ rates) (hc : S.card ≤ 48) :
    |a * (48 - (S.card:ℤ))| ≤ unitZ ∧
    |a * (48 - (S.card:ℤ)) - need S| ≤ 49*unitZ := by
  have h := constants.2.2.2.1 _ hr
  have hh : a * (48 - (S.card:ℤ)) ≤ penny * 48 :=
    mul_le_mul h.2 (by omega) (by omega) constants.2.1.le
  have hl : 0 ≤ a * (48 - (S.card:ℤ)) := mul_nonneg h.1.le (by omega)
  have hg := abs_le.mp (debt_word hc)
  have := constants.1
  have := constants.2.1
  simp only [abs_le]
  unfold unitZ U penny at *
  omega

theorem core_credit_word (hc : |z| ≤ 49*unitZ) (hf : |f| ≤ 22*unitZ)
    (l : List ℤ) (hn : l.length ≤ 22) (h : ∀ u ∈ l, |u| ≤ 23*unitZ) :
    |z+f+l.sum| ≤ 577*unitZ ∧ Signed 64 (z+f+l.sum) := by
  have hb := bounded_total l hn (by decide : 0 ≤ 23*unitZ) h
  have hh : |z+f+l.sum| ≤ 577*unitZ := by
    simp only [abs_le] at *
    omega
  exact ⟨hh,word64 (hh.trans (by decide))⟩

theorem tail_credit_word (hc : |z| ≤ 49*unitZ) (l : List ℤ)
    (hn : l.length ≤ 95) (h : ∀ u ∈ l, |u| ≤ unitZ) :
    |z+l.sum| ≤ 144*unitZ ∧ Signed 64 (z+l.sum) := by
  have hb := bounded_total l hn constants.2.2.1.le h
  have hh : |z+l.sum| ≤ 144*unitZ := by
    simp only [abs_le] at *
    omega
  exact ⟨hh,word64 (hh.trans (by decide))⟩

theorem core_ops {g u : ℤ} (hs : |z| ≤ 600*unitZ)
    (hx : |x| ≤ 23*unitZ) (hy : |y| ≤ 23*unitZ)
    (hf : |f| ≤ 23*unitZ) (hw : |w| ≤ unitZ) (hg : |g| ≤ unitZ) (hu : |u| ≤ 48*unitZ) :
    let yes := y+w
    let rest := z - max x yes
    Signed 64 (z+f) ∧ Signed 64 (z-f) ∧ Signed 64 yes ∧ Signed 64 rest ∧
    Signed 64 (rest+x) ∧ Signed 64 (rest+yes) ∧ Signed 64 (rest+yes+g) ∧
    Signed 64 (u-w) := by
  simp only [abs_le] at *
  have := constants.2.2.1
  refine ⟨word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_⟩
  all_goals rw [abs_le]; omega

theorem tail_ops {u d : ℤ} (hs : |z| ≤ 144*unitZ)
    (hx : |x| ≤ unitZ) (hy : |y| ≤ unitZ) (hd : |d| ≤ unitZ)
    (ha : |a| ≤ penny) (hu : |u| ≤ 48*unitZ) :
    let rest := z-x
    Signed 64 rest ∧ Signed 64 (rest+y) ∧ Signed 64 (rest+y+d) ∧
    Signed 64 (rest+y+d-a) ∧ Signed 64 (u-d) := by
  simp only [abs_le] at *
  have := constants.2.2.1
  have : penny ≤ unitZ := by decide
  refine ⟨word64 ?_,word64 ?_,word64 ?_,word64 ?_,word64 ?_⟩
  all_goals rw [abs_le]; omega

theorem residue_ops {r v : ℕ} (hp : 2 ≤ p) (hl : p ≤ 1000000)
    (hr : r < p) (hv : v < p) :
    v ≤ r+p ∧ fits 32 (r+p) ∧ fits 32 (2*p) ∧
    v ≤ 2*p-r ∧ (r+p-v)%p < p ∧ (2*p-r-v)%p < p ∧ (p-r)%p < p := by
  refine ⟨by omega,?_,?_,by omega,Nat.mod_lt _ (by omega),Nat.mod_lt _ (by omega),
    Nat.mod_lt _ (by omega)⟩ <;> norm_num [fits] <;> omega

theorem products (hp : p ≤ 1000000) (hq : q ≤ 1000000) : fits 64 (p*q) :=
  lt_of_le_of_lt (Nat.mul_le_mul hp hq) (by decide)

theorem table_products (hp : p ≤ 503) (hq : q ≤ 503) : fits 32 (p*q) :=
  lt_of_le_of_lt (Nat.mul_le_mul hp hq) (by decide)

theorem direct_sum (h : n ≤ 48) (l : List ℕ) (hs : l.length+n ≤ 48) :
    fits 64 (n*(U/2) + (l.map upper).sum) := by
  have hh : (l.map upper).sum ≤ l.length*(U+1) := by
    induction l with
    | nil => simp
    | cons x l ih =>
      simp only [List.length_cons] at hs
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
      have hx : upper x ≤ U+1 := Nat.add_le_add_right (Nat.div_le_self _ _) 1
      have := ih (by omega)
      omega
  norm_num [fits,U] at *
  omega

end Audit.Exec
