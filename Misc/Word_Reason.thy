(* Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
   SPDX-License-Identifier: MIT *)

theory Word_Reason
  imports Word_Cast_Simplifier Word_Lib.Word_Lib_Sumo HOL.SAT
begin

text\<open>A single method for word goals after the caller has exposed the relevant definitions.
Try casts, then normalize unsigned arithmetic to natural arithmetic modulo the word size.
Remaining goals use concrete-width or symbolic bit reasoning. Supplying \<open>simps:\<close>
exposes a representation; \<open>facts:\<close> supplies explicit bounds.\<close>
ML \<open>
fun guard_word_reason_tac tac st =
  let
    fun guard next = Seq.make (fn () =>
      (case next () of
        NONE => NONE
      | SOME (result, rest) => SOME (result, guard (fn () => Seq.pull rest)))
      handle TERM _ => NONE | THM _ => NONE | TYPE _ => NONE)
  in guard (fn () => Seq.pull (tac st)) end
\<close>

method_setup safe_word_bitwise =
  \<open>Scan.succeed (fn ctxt => Method.SIMPLE_METHOD (fn st =>
    guard_word_reason_tac (Word_Bitwise_Tac.tac ctxt 1) st))\<close>

method_setup safe_satx =
  \<open>Scan.succeed (fn ctxt => Method.SIMPLE_METHOD' (fn i => fn st =>
    guard_word_reason_tac (SAT.satx_tac ctxt i) st))\<close>

text\<open>Bounds on a natural index and its offset can establish a word inequality
without expanding the word into bits.\<close>
lemma word_of_nat_scaled_sum_le:
  fixes c b :: "'a::len word"
  assumes \<open>n * unat c + m \<le> unat b\<close>
    shows \<open>word_of_nat n * c + word_of_nat m \<le> b\<close>
proof -
  have eq: \<open>word_of_nat n * c + word_of_nat m = word_of_nat (n * unat c + m)\<close>
    by simp
  show ?thesis unfolding eq by (rule word_of_nat_le[OF assms])
qed

text\<open>A natural bound on a scaled word index and offset gives a strict word bound.\<close>
lemma word_scaled_product_sum_less:
  fixes i c d b :: "'a::len word"
  assumes \<open>unat i * unat c + n * unat d < unat b\<close>
  shows \<open>i * c + word_of_nat n * d < b\<close>
proof -
  have \<open>i * c + word_of_nat n * d = word_of_nat (unat i * unat c + n * unat d)\<close>
    by simp
  also have \<open>... < b\<close>
    by (rule word_of_nat_less[OF assms])
  finally show ?thesis .
qed

lemma word_scaled_sum_less:
  fixes i c b :: "'a::len word"
  assumes \<open>unat i * unat c + m < unat b\<close>
  shows \<open>i * c + word_of_nat m < b\<close>
proof -
  have \<open>i * c + word_of_nat m * 1 < b\<close>
    by (rule word_scaled_product_sum_less) (simp add: assms)
  then show ?thesis by simp
qed

text\<open>Reduction modulo the word size cannot increase an unsigned product.\<close>
lemma unat_scaled_word_sum_less:
  fixes i c d :: "'a::len word"
  assumes \<open>unat i * unat c + unat d < k\<close>
  shows \<open>unat (i * c) + unat d < k\<close>
proof -
  have \<open>unat (i * c) \<le> unat i * unat c\<close>
    by (simp add: unat_word_ariths)
  then show ?thesis using assms by linarith
qed

text\<open>Adding a word without overflow cannot decrease its unsigned value.\<close>
lemma word_le_add_no_wrap:
  fixes x y :: "'a::len word"
  assumes \<open>unat x + unat y < 2 ^ LENGTH('a)\<close>
  shows \<open>x \<le> x + y\<close>
proof -
  have \<open>unat (x + y) = unat x + unat y\<close>
    using assms by (simp add: unat_add_lem)
  then show ?thesis by (simp add: word_le_nat_alt)
qed

text\<open>A product of positive words remains positive if its natural product fits
within the word width.\<close>
lemma word_mult_positive_no_wrap:
  fixes x y :: "'a::len word"
  assumes \<open>0 < x\<close> \<open>0 < y\<close>
      and \<open>unat x * unat y < 2 ^ LENGTH('a)\<close>
  shows \<open>0 < x * y\<close>
proof -
  have \<open>unat (x * y) = unat x * unat y\<close>
    using assms(3) by (simp add: unat_word_ariths)
  then show ?thesis using assms(1,2)
    by (simp add: word_less_nat_alt)
qed

lemma word_mult_at_least_one_no_wrap:
  fixes x y :: "'a::len word"
  assumes \<open>0 < x\<close> \<open>0 < y\<close>
      and \<open>unat x * unat y < 2 ^ LENGTH('a)\<close>
  shows \<open>1 \<le> x * y\<close>
  using word_mult_positive_no_wrap[OF assms]
  by (simp add: word_less_nat_alt word_le_nat_alt)

text\<open>A bounded natural product gives a word product bound, including
when the word factors appear in the reverse order.\<close>
lemma bounded_word_of_nat_product:
  fixes c b :: "'a::len word"
  assumes \<open>n * unat c \<le> unat b\<close>
  shows \<open>c * word_of_nat n \<le> b\<close>
proof -
  have nat: \<open>n * unat c + 0 \<le> unat b\<close>
    using assms by simp
  have \<open>word_of_nat n * c + word_of_nat 0 \<le> b\<close>
    by (rule word_of_nat_scaled_sum_le[OF nat])
  then show ?thesis by (simp add: mult.commute)
qed

text\<open>Each offset stays within one block, so increasing the block index
strictly increases the encoded word whenever the upper address does not wrap.\<close>
lemma scaled_word_offset_order:
  fixes i j c d :: "'a::len word"
  assumes less: \<open>i < j\<close>
      and offset: \<open>a * unat d < unat c\<close>
      and upper: \<open>unat j * unat c + b * unat d < 2 ^ LENGTH('a)\<close>
    shows \<open>i * c + word_of_nat a * d < j * c + word_of_nat b * d\<close>
proof -
  have ij: \<open>unat i < unat j\<close>
    using less by (simp add: word_less_nat_alt)
  have ij_next: \<open>unat i + 1 \<le> unat j\<close>
    using ij by simp
  have mul_le: \<open>(unat i + 1) * unat c \<le> unat j * unat c\<close>
    by (rule mult_right_mono[OF ij_next]; simp)
  have nat_lt: \<open>unat i * unat c + a * unat d <
      unat j * unat c + b * unat d\<close>
    using offset mul_le by (simp add: algebra_simps)
  have lhs: \<open>i * c + word_of_nat a * d =
      word_of_nat (unat i * unat c + a * unat d)\<close>
    by simp
  have rhs: \<open>j * c + word_of_nat b * d =
      word_of_nat (unat j * unat c + b * unat d)\<close>
    by simp
  have lower: \<open>unat i * unat c + a * unat d < 2 ^ LENGTH('a)\<close>
    using nat_lt upper by linarith
  have lhs_unat: \<open>unat (i * c + word_of_nat a * d) =
      unat i * unat c + a * unat d\<close>
    by (simp only: lhs unat_of_nat_eq[OF lower])
  have rhs_unat: \<open>unat (j * c + word_of_nat b * d) =
      unat j * unat c + b * unat d\<close>
    by (simp only: rhs unat_of_nat_eq[OF upper])
  show ?thesis
    using nat_lt by (simp add: word_less_nat_alt lhs_unat rhs_unat)
qed

text\<open>A cast can only decrease the unsigned value of a masked word.\<close>
lemma masked_word_cast_bound:
  fixes x :: "'a::len word"
  assumes \<open>k \<le> LENGTH('a)\<close> \<open>2 ^ k \<le> n\<close>
  shows \<open>unat (ucast (x && mask k) :: 'b::len word) < n\<close>
proof -
  have \<open>unat (ucast (x && mask k) :: 'b word) \<le> unat (x && mask k)\<close>
    by (simp add: unat_ucast)
  also have \<open>... < 2 ^ k\<close>
    using assms(1) by (simp add: word_unat_mask_lt word_size)
  also have \<open>... \<le> n\<close> by (rule assms(2))
  finally show ?thesis .
qed

text\<open>A natural index below a word bound remains below it after a
representation cast, provided it fits in the source word.\<close>
lemma bounded_nat_word_cast:
  fixes b :: "'b::len word"
  assumes \<open>n < unat b\<close> \<open>unat b \<le> 2 ^ LENGTH('a)\<close>
  shows \<open>(ucast (word_of_nat n :: 'a::len word) :: 'b word) < b\<close>
proof -
  have a: \<open>n < 2 ^ LENGTH('a)\<close> using assms by linarith
  have b: \<open>n < 2 ^ LENGTH('b)\<close> using assms(1) by (meson less_trans unat_lt2p)
  have eq: \<open>unat (word_of_nat n :: 'a word) = n\<close> by (rule unat_of_nat_eq[OF a])
  show ?thesis using assms(1) b by (simp add: word_less_nat_alt unat_ucast eq)
qed

text\<open>Normalize unsigned word arithmetic to natural arithmetic modulo the word size.
A comparison bound discharges the no-wrap condition; modular addition and
multiplication then collapse nested word operations.\<close>
lemma word_nat_bounded_mod:
  fixes b :: "'a::len word"
  assumes \<open>n \<le> unat b\<close>
    shows \<open>n mod 2 ^ LENGTH('a) = n\<close>
proof -
  have \<open>n < 2 ^ LENGTH('a)\<close> using assms unat_lt2p[of b] by linarith
  then show ?thesis by simp
qed

lemma word_nat_bounded_mod_less:
  fixes b :: "'a::len word"
  assumes \<open>n < unat b\<close>
    shows \<open>n mod 2 ^ LENGTH('a) < unat b\<close>
proof -
  have \<open>n \<le> unat b\<close> using assms by simp
  then have \<open>n mod 2 ^ LENGTH('a) = n\<close> by (rule word_nat_bounded_mod)
  then show ?thesis using assms by simp
qed

method word_nat_normalize uses facts simps =
  (insert facts;
   simp add: simps word_less_nat_alt word_le_nat_alt unat_word_ariths
     unat_of_nat mod_add_eq mod_mult_eq mod_mult_left_eq mod_mult_right_eq
     mod_less word_nat_bounded_mod word_nat_bounded_mod_less mult.commute unat_gt_0 Suc_le_eq)

method word_range uses facts simps =
  (solves \<open>word_nat_normalize facts: facts simps: simps\<close>
   | solves \<open>insert facts; simp add: simps unat_ucast word_less_nat_alt\<close>
   | solves \<open>insert facts; rule unat_scaled_word_sum_less;
       simp add: simps word_less_nat_alt unat_of_nat_eq; linarith\<close>
   | solves \<open>insert facts; rule scaled_word_offset_order;
       simp_all add: simps word_less_nat_alt\<close>
   | solves \<open>insert facts; rule masked_word_cast_bound; simp_all add: simps\<close>
   | solves \<open>insert facts; rule bounded_nat_word_cast; simp_all add: simps\<close>)

method word_reason uses facts simps =
  (solves \<open>word_cast_simp simps: simps\<close>
   | solves \<open>word_range facts: facts simps: simps\<close>
   | (simp_all add: simps Let_def mask_eq_exp_minus_1 push_bit_eq_mult;
      solves \<open>safe_word_bitwise; safe_satx\<close>)
   | (simp add: simps;
      solves \<open>all \<open>intro conjI impI; safe_word_bitwise\<close>\<close>)
   | solves \<open>safe_word_bitwise; safe_satx\<close>
   | solves \<open>auto simp: simps word_eq_iff bit_simps\<close>)

end
