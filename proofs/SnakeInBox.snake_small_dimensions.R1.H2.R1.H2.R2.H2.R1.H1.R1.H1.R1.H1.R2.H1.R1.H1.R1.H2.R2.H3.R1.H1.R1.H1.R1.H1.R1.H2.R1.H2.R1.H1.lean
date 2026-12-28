import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib
namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast
namespace CollectiveLeaf
open ReplayFast

def rootDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def prevDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 15 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3b40eb03a40e8039c0e603900da035c0d503500d303480d103400ce032c0c803140c002fc0be02c40a702980a502900a202840a0027c09a0254094024c0920244090023808b022808902200590158053014804f013404b01280490120047011002b0094024006c01a00640180058014 else (if page < 2 then 0x6ac1a8069c1a606901a306881a106801970648191063418c061817c05e81730590161057c15d055c14d0514144050c141050013e04f413b04e813904e013704d413404c413004bc12e04b412c04a8129049c124048811d043410c042c10a04241080410103040810103fc0f403c40f0 else 0x93823b08e423508cc23208c423008a4210083820b081c205080c202080420007fc1fe07f41fc07ec1f907e01f707d81f507d01f307c81f107c01ef07b81ed07b01eb07a81e907941e207801de07601cf07341cb07241c8071c1c607141c207001bf06f81bd06e81b206c01af06b81ac)) else (if page < 5 then (if page < 4 then 0xb302ca0b1c2bf0aec2ba0ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7829d0a5c2960a502930a302860a0027109c026f09b826d09b026b09a826909a026709982640984260097c25e097425c096c25a09642580948250 else 0xedc3b60e7839d0e7039b0e643980e5036e0db436c0dac3520d4434f0d343410d0033e0cf43290ca03270c983250c903180c5c3160c543140c4c3060c143030c083010c002fd0bf02fb0be82f90b982e50b902df0b782dd0b702db0b642d70b582d50b502d30b482d10b402cf0b382cd) else (if page < 6 then 0x11f847d11f047b11e847911e047411c8467118045f116c45a1164458115044c111044010f843b10e843910e0420107c41e106c4160ff03fb0fe83f90fe03f60fd03f20fc43f00fbc3e40f8c3e20f843e00f7c3dd0f703db0f683d90f603d70f583d50f4c3cb0f083c10efc3bc0ee43b8 else 0x15945641588561158055f157855d154054e1534546150053f14f853d14f053b14e853914e053714bc52c14a8528148051d146c51914605171454513144850f143850d143050b14285091420507141850314084ee13b44ec13ac4ea13a44e8139c4e312e04b612d44b312c84af12b84ad))) else (if page < 11 then (if page < 9 then (if page < 8 then 0x18c463018bc62e18ac62a18a4628189860d181460017f85fd17f05fb17e85f917e05f417cc5f217bc5ea178c5de17745d217445c817105c317085bb16d45b416cc5b216c45ae16b45ac16a85a916a05a2167c59e1614584160c581160057e15e057415b456c15ac56a15a4568159c566 else 0x1bb86ed1ba86e91ba06e61b906db1b306cb1b206c71b106c01afc6be1af46bc1aec6ba1ae46b81adc6b41ac86b11ab06ab1aa06a31a546941a486901a386891a0c67c19cc66f19a06671994664198c662197c65e197065b19686591960657195865519506531948651193064a1924648) else (if page < 10 then 0x1e507901e3c78e1e3478a1e247881e1c7861e147841e0077f1de07701dbc7681d9c7651d8475f1d587551d1c7431d0073b1ce47381cc472a1ca47281c9c7261c947241c8c7211c8071f1c7871d1c7071b1c687191c607171c587151c507131c487111c3070b1c287091c206f21bc46ef else 0x20d483420ac82a20a4828209c8262094824208c8222084820207c81820248011fe87f71fd47f41fcc7f21fc47f01fbc7ee1fb47ec1fac7ea1f947dc1f687d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f307cb1f287c91f207c71f187c51f107c31ef87bd1ef07bb1ee879e1e58795)) else (if page < 13 then (if page < 12 then 0x247491c246c91a2464918245c91624508fb23e08f123bc8ee23b08e8238c8de236c8da23608d723588d523508d3233c8ce23348cb22f48bb22d88ad22b08ab22a88a922a089c225c891223088b2228889222088722188852210883220888121c8871215c8562154851213c8482118839 else 0x277c9dd27709db27649d727589d527509cf27349c226e49b826dc9b626d49b026949a0267c99e267499c266c99a265c996265499425cc97225c096f25b496b25989652590963257495c256c95a25609572558954254c9522544950253c94d250093e24f493824bc92e24b492c24ac92a) else (if page < 14 then 0x29d8a7429cca7229c4a7029bca6c29aca6a29a4a682998a64298ca622984a60297ca5e2970a5b2968a592960a512938a4a2918a45290ca422904a4028fca3d28eca3828d0a3328c8a3128c0a2f28b8a2b28a4a282848a0f2838a0d2830a0928189f927d09f327b09e4278c9e227849e0 else 0x514d44f513944d51314455111443510943350c9430507d41e507141950614175059415505141250313fe4ff53fc4fed3f94fc90a14281052414104b41190153fc8fcc3e80f6c3cc4ef53a58dc93584cf23184b1e2a3ca8e2a34a8b2a20a872a18a852a0ca8029fca7e29f0a7929e0a77)))) else (if page < 22 then (if page < 18 then (if page < 16 then 0x55255475515543550553c54e553754d952f54a15265491520547d51d5429509542150754195055411503540950153dd4f653c94f153bd4ea53854ca52fd4be52f54bc52e14b652894a1527549c526d499526149752594955231488520d482520147f51f947d51f1473518d4625185454 else (if page < 17 then 0x5b296c85b0d68f5a356855a0167c59d5668599d665598d65f597965d596d654593d64e5931649590563c58e163758d163358bd62d58a96295899623588561e5869615580d60157fd5fd57e55f457b95cd57095c056f15ba56e55b256c55ad56b15a9566d587561957c55dd57555a9569 else 0x5f8d7db5f597cf5ef97b85edd7b35e917a35e857a05e6d7995e617975e4178e5e2d7895e217865e117805df977d5dc57705dbd7695da17655d8d7535d4574c5d2d7495d097365ca17255c7d71d5c557045c096fd5be96f85bc56f05bb96ea5b916e15b6d6da5b616d75b596d25b416cb)) else (if page < 20 then (if page < 19 then 0x672d9ca671d9c466cd9a06625988660197b65d196765959636569959654d94a648591a64658e963298c863118be62f18b962d58ae62a18a5628d8a06269898625d8956245890621d87861d987361b986c61a5863615984c60e983860dd83360c983160bd828608d81860117ee5fb17eb else 0x6c25b086c0daf86bddaec6ba9ae96b99ae56b5dabe6af1abb6ae5ab76ad9ab56ac1aaa6a69a996a55a8f6a39a8d6a2da846a05a7e69f5a7669d5a7069b5a6c695da4d6919a3b68e9a3868cda2a68a5a286899a216869a196861a156835a0c6825a0367f19fa67e19f767d99f367c59cd) else (if page < 21 then 0x7409cec7375cdb7341ccf72c1cab72a1ca6726dc957241c8d7221c757191c577159c487101c3c705dc0d7009bf26fadbe76f61bd66f41bcf6f21b9d6e65b966e3db886e05b776dd5b646d61b4e6d25b466cf1b356cd1b326cc1b2e6cb1b256c8db226c79b1d6c65b186c4db116c31b0b else 0x7975e557945e4578f1e3a78bde237889df577c1deb7741dc97721dc5770ddb676c1daf76b9da77699da27679d9b765dd947649d8b7629d88761dd7f75f9d7c75e5d7875ddd6f75a1d677599d647581d58754dd52753dd4d752dd497515d4374e9d2c74a9d297495d1f7479d137429d04))) else (if page < 26 then (if page < 24 then (if page < 23 then 0x7fc9feb7fa9fe97f99fe57f69fd77f35fb47e8df977e59f937e49f8b7e09f817e01f7b7de9f5d7d41f4b7d19f427d01f3f7cf5f3a7cc9f227c85f1e7c31f097c1df067c09f007bd5eee7badeea7ba5ee87b99ee57b8dee07b71edb7b69ed47b49ed17b3dec67b11ea07a6de7879dde67 else 0x859a161857615c8566156855614b852214584fa13584ca13184be128849211f844a111843210a842610884160f583b60d3834a0c5830e0bd82ea0b482aa0a882960a4828608681e207681ae06a81a60618172053814a04f811603a80e603880de03580c202f809201d80420007fd9ff5) else (if page < 25 then 0x8f3e3c88f163be8ee23b78ed63b48ebe3ae8eb63ac8e9a3a48e763988e4e38e8e223868e163848e0e3828df63788dd23698d163368c5230f8c1e2fe8af62958a4e29189e6264897224e891223888b222b887220c87d61f487ae1e4875a1a1862e18a861a18485f617885c617085b216b else 0x957e556952653494ca52c945e516938e4c392e24b492a24a692864959252490923a489921e482920247f91fa47891d647291c647091ba46c91a6462917e45d9166456914e444910a43b90e643590be42d90aa424906a4089016403900a4008ff23f78fd63ec8fa63e58f923e28f7e3d6)) else (if page < 28 then (if page < 27 then 0x9b966e39b8a6e19b826de9b766dc9b6e6d99b626d39b0e6c19b026bf9afa6bb9aea6b89ade6b69ad66b49ace6b29ac66b09abe6ae9ab66ac9aae6aa9aa66a89a9e6a69a966a39a8a6a19a8269f9a7a69d9a7269b9a6a6949a4a68c9a1a68399fe67e996e630978a5a7960657d95f2578 else 0x9e967a49e8e7a29e867a09e7e79e9e5e7939e4a7919e1a7859e0677e9db27639d867609d7a75d9d4e7429d0673f9cf27389cc272c9cae72a9ca67289c9a7259c8e7219c8271f9c7a71d9c727179c5a7119c3670b9c2a7099c227079c1a7049c0e6fd9bf26fb9be26f59bd26f29bc66e7) else (if page < 29 then 0x9fa27e79f9a7e59f927e39f8a7e19f827df9f7a7dd9f727db9f6a7d99f627d79f5a7d59f527d39f4a7d19f427cf9f3a7cd9f327cb9f2a7c99f1e7c69f167c49f0a7c19f027bf9efa7bd9ef27bb9ee67b89ede7b69ed67b49ece7b29ec67b09ebe7ae9eb67ac9eae7aa9ea67a89e9e7a6 else 0x2861a0c6826a0327fc9fee7fa9fe67f89fde7f69fd67f49fca7f19fc27ef9fba7ed9fb27eb9faa7e9)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<1879 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
noncomputable def s0 : Store4 := build4 6 seedValue

theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 23, refAt (1856+i.val)<10338 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<1879) : refAt i<10338 := by
  by_cases he0_15 : i<960
  · by_cases he0_7 : i<448
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := inPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_11 : i<704
      · by_cases he7_9 : i<576
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
  · by_cases he15_22 : i<1408
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := inPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := inPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
    · by_cases he22_26 : i<1664
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := inPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5284, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<1879) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5284, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60589320786740913 236654078966042318 220187775644405254 130119747352464026) (.w4 263538955031878806 251150323855724114 40328898120882902 163050773347106942)) (.seq (.w4 185425495765353122 128430180233711470 251150323835145858 77026664212529154) (.w4 77479318262714326 76071122920474326 129552300507993894 8233493282233694))) (.seq (.seq (.w4 130401320992571730 263535016539655530 138982017355550290 129832620197485906) (.w4 264235564367944930 185428360505787614 264379630457524082 236654027421716102)) (.seq (.w4 74665165435768370 262408979320868466 264558670576160654 43421464607267941) (.w4 228911455522981114 117308843461120646 123782493032877918 11893153147853966)))) (.seq (.seq (.seq (.w4 128567975665143342 128992627675303482 130960482914209650 74946631822547526) (.w4 140112027421576782 134517518969543382 4996389316526265 188946892207882242)) (.seq (.w4 82685647489797762 108300635006240478 60448613172971510 97604439710698206) (.w4 30470579029876062 133071197258587478 95497105446735406 139124666104356162))) (.seq (.seq (.w4 130823563652304522 128711655208717894 74663524762197330 124208841560100466) (.w4 251150323852316266 258296549208693462 40463722415460586 130960474367524970)) (.seq (.w4 251150323729635910 137576668519045846 74472713164698 119841516951769322) (.seq (.w4 108300635006241070 61011537357113334 98308122857375414 120967369583168226) (.w4 128431017876721278 127723061060896842 95497105446735766 257483205885628010)))))) (.seq (.seq (.seq (.seq (.w4 263820464492711502 236654079087808382 251150323730288198 43424972540975830) (.w4 216390874232063226 210336361913192202 130115748747742766 130964090762366582)) (.seq (.w4 261142397621312070 134517518995233494 117308967986858889 251150323734220598) (.w4 64531941662165927 129412039910688506 99997187570470638 186410675406575562))) (.seq (.seq (.w4 193444028023770558 133350056570454250 140248761998184154 128849094162190230) (.w4 138982515440422482 62278527103471242 261142397617375998 104962646440614614)) (.seq (.w4 104919799957754089 262412904886242934 236654079087808382 60454720680693318) (.w4 98306997590624994 263816358505946446 140112109025697090 129376139367619554)))) (.seq (.seq (.seq (.w4 188664386429851922 70017263389184086 171770106816039754 62841258034530134) (.w4 104920207749221954 61017670576311938 263956150946694838 130960478619245918)) (.seq (.w4 128993976303685026 262408979326508362 236654078960537294 130256469045743506) (.w4 260157209571956850 262447608250830734 62843856379254745 128567636465487494))) (.seq (.seq (.w4 82262898104274338 140108123235748114 264066756151811042 130396978871077350) (.w4 263534866115532606 81700622454688478 16399871015847738 31458606268222934)) (.seq (.w4 4433499348730746 129975019950768150 94085830698929794 134338028010671694) (.seq (.w4 129833247348166262 140112027421580514 262408880521944034 49610343921847714) (.w4 7671148756272018 241720735921540690 138982515559960462 259454208257658350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251150323815091830 236654083265993430 129552300523429215 61012224524616146) (.w4 125475539122980894 257483205768449766 104962358781218702 497170419880377)) (.seq (.w4 188377151838158974 133915708089244590 140111546484461286 123781822009154530) (.w4 124625028153544286 129979138621375358 71333140564550 134197114317512030))) (.seq (.seq (.w4 95497105446735594 257483205885628010 125615585197363086 263819644031540514) (.w4 123782424299737047 134338027915641726 241724300749901422 221734633903262631)) (.seq (.w4 130397142109195382 2047945678854386 46940825235293438 634566431670578) (.w4 104920774703906830 126315793727950278 220187775643488150 125616147725093530)))) (.seq (.seq (.seq (.w4 123923355078298630 139545572713766218 128570917721933490 129411807893196374) (.w4 262407905460030062 251150323849825906 119981694996683478 89161792493783058)) (.seq (.w4 13866579060394962 220187775621857646 130119747352464026 142639413936331926) (.w4 236654078897753982 241720912010481222 61293702791011298 129551093666616738))) (.seq (.seq (.w4 124623546422465242 31460581876633022 71333207278458 129974272515972294) (.w4 129833247268212454 125616066120981730 142639413936332066 236654078897753982)) (.seq (.w4 241720912010481222 233278821981461474 40889113228942362 4433851529887758) (.seq (.w4 188377151801984570 259169461575548930 92256247678439042 263816774969134574) (.w4 126315991174942426 220187775645322810 122801466673536150 130817335949725322)))))) (.seq (.seq (.seq (.seq (.w4 251150323730288198 159635850410531542 499438162608186 75225899080552010) (.w4 249320379954561046 130680532642235650 92256247643704926 130259767585345246)) (.seq (.w4 71428207499876466 241724300749901426 178247042033945511 16399871015852466) (.w4 31599515387497942 264521883947436654 264378621087518274 71428207480606318))) (.seq (.seq (.w4 134338028019322314 128145767508020782 129833247348166262 125616066120981730) (.w4 130959370489109794 128567687840862078 241724300749901398 44970031077628486)) (.seq (.w4 49332383097100226 124060111246007606 247346795105158594 14003429483552090) (.w4 128145338000284878 139263986212867702 129973533780413922 130960066416544326)))) (.seq (.seq (.seq (.w4 60310272334696406 129130569239039622 140112027421580578 238733948118309858) (.w4 262268289050542138 129416102817761666 257483205776181494 241724300749905186)) (.seq (.w4 130393693325532427 129551424352489026 31315051281318354 774191485617046) (.w4 92398149103459246 129416102859442802 139544967196117238 134338028010669746))) (.seq (.seq (.w4 128567636465487494 257485954543718002 125615585197363086 43702968480668962) (.w4 130115624141394422 251150323815091830 169240773676210902 81987607889254762)) (.seq (.w4 128423368368790858 233980028013188862 131804461053580458 32300209237069246) (.seq (.w4 249316484247912698 93805523987009118 128848041860990958 236654186340749006) (.w4 129833247348166262 140112027421580514 262408880521944034 122784038))))))))
def a0 : List (Nat × Nat) := [(1082,1277630288182436529286920544288),(955,90065257421011610750523083848889745425),(1864,1148521267663364158),(1872,323980884788225359285352569922066098053166),(1878,391223811319160601012263428103),(1344,623960469669247345787096145927),(745,57128644784224712346042375),(1013,2441091194358227006),(573,673492882795643191828114710535),(936,20071206040477433839644)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131840195222507169 139124782063878469 130252972939087474 129134035172792434) (.w4 236657463509716878 9641890367181995 234262748432367618 10907539920460282)) (.seq (.w4 125612063214735058 220187775537188290 251150323730291426 129941567512451798) (.w4 139406257045703238 124065776080192682 130115662842105546 220187775537188338))) (.seq (.seq (.w4 186167889562242958 159668052821607785 49752138838514490 14007290776721990) (.w4 140112027505462902 233942327984069602 150378300670676630 123920730779353138)) (.seq (.w4 31458794133750158 41310707173624390 169382439913717762 81704475100384858) (.w4 133211844616849214 236654186340749014 95497105446735366 125612179296685674)))) (.seq (.seq (.seq (.w4 128990261083310374 4440607723425678 47076713507258678 131808515731821738) (.w4 209492714373026539 41310707126703362 228914397488021506 125612063214735050)) (.seq (.w4 14007733097008286 774191682489974 257487243085940026 170366683390086818) (.w4 140108110510624322 129936117203672034 233980023620438590 1763807785980778))) (.seq (.seq (.w4 234679991655138514 4433563901824610 14009060229447702 130115748837396034) (.w4 140112027505462902 262408880521944034 129941567414799810 93945097538705458)) (.seq (.w4 31738002489413250 233980328594440198 236654182045257418 251150323727669974) (.seq (.w4 207099166761520626 257483205759402450 170405290866446222 128706728844005953) (.w4 130114666406025458 251150323815091830 7568421834791638 130399001828727982)))))) (.seq (.seq (.seq (.seq (.w4 781308248262210 32159501784645650 2045892668359566 95494240707350246) (.w4 82405632932646506 142639289242421986 220187775566025898 262409069478350478)) (.seq (.w4 251150323849825906 60557968469859030 260864891223475902 17804277972008974) (.w4 250723859179046458 129410987555101614 129133867675358362 95497105446735430))) (.seq (.seq (.w4 257483205885628010 125615585197363086 185603242985594146 500305925183337) (.w4 17240477633938138 70392418736758 2048302321436074 104923746913033414)) (.seq (.w4 185566344884718150 133774833322888846 130256516289465862 251150323849828466) (.w4 131808665928276694 45112112960869546 129378600283737822 129972030580001390)))) (.seq (.seq (.seq (.w4 55948814657325638 40743505026679682 186131979255481470 130119030097120998) (.w4 140112027505462902 262408880521944034 131805010850416934 65236419522499755)) (.seq (.w4 16399853851577298 31315051199536318 236654078966697702 129974903874195346) (.w4 140112027421575750 263081451999402978 158685759522937442 41730261026410362))) (.seq (.seq (.w4 133634310400443530 220187775641786950 241724300749905046 258892272865679411) (.w4 217932015780431418 131806338029264142 142639289199953942 260157209576541682)) (.seq (.w4 257485954543718002 260195808437145486 146300564150750817 126313448658244902) (.seq (.w4 44969443724168818 251150323815091830 242674623338846934 259453513300509138) (.w4 126315875165866330 130114632046546402 138985646591119246 14003502680543191))))))) (.seq (.seq (.seq (.seq (.seq (.w4 262265553062789130 142645452627841466 129975028441094650 130119030058191462) (.w4 251150323815091830 4011122703964886 128422968874696750 228914397694592134)) (.seq (.w4 220187775645325894 125052635243941774 245207898256772970 43419003372765498) (.w4 260157157910184334 49329917755067842 257485954543715582 46837776090468238))) (.seq (.seq (.w4 84093263002275449 262405109359119938 185566366406483226 257485954543718002) (.w4 32025155441069966 119138820584867386 139543068880340670 124202863089487498)) (.seq (.w4 212868945177025850 99293804987358162 261141976857642678 130678715871333738) (.w4 35115062056518582 236654078960537074 128567636375834514 251150323849825906)))) (.seq (.seq (.seq (.w4 125053197767875286 237637862696983831 139405561136877122 4153003633349050) (.w4 125053253618171918 126319117910871754 257485954543718002 262025395785764750)) (.seq (.w4 252413795723185773 113651000252239442 261142371806939874 261990773939707138) (.w4 140112027421576562 186236360995838946 186552057130320606 133071257372531302))) (.seq (.seq (.w4 236654186340617934 139126671738870486 187361934389743246 123781389304139598) (.w4 108300286974823590 12879324929786130 261421037910035178 129978189561662950)) (.seq (.w4 130256456160841434 139122789075064946 130115503925956458 112245523700194454) (.seq (.w4 37827003422935894 129552648400082305 37788958504976658 8796425908323398) (.w4 774633975120030 130682366520007622 123927297861030894 20196364546411994)))))) (.seq (.seq (.seq (.seq (.w4 121104671048666626 224972854527725170 126315978204845434 220187775646240462) (.w4 40889113047669910 251150323835148870 97888362908910663 103375007466588798)) (.seq (.w4 82264074919544494 124628245212104998 140252129255427630 128145406720413590) (.w4 257483205756128730 129552107290692726 103414246409310094 89158038564441705))) (.seq (.seq (.w4 31740815487471082 134053043950521890 139122814852861670 140111546385502070) (.w4 103339386086038498 128708369526489554 9645034226123118 2042065842015682)) (.seq (.w4 102108473159388530 42438256381202042 131101040002141914 43003160540286582) (.seq (.w4 241723858275865018 187359666751213454 60168581354952862 130677272717887158) (.w4 56366315594388202 10907157495743362 134338027974492450 130115748747742766))))) (.seq (.seq (.seq (.w4 130401278285123062 133772277794543866 130256546359086598 159667992891431026) (.w4 140111546484458634 160619543846656994 164600238723632890 19213916372535086)) (.seq (.w4 7671135980821446 260157084866121150 20199590066851290 112242117773426746) (.w4 193450543371062102 133352625074406582 257485954543718030 236651334506185926))) (.seq (.seq (.w4 94548072302320342 99011196091963057 98166242873116350 97181110553873130) (.w4 168821474280410698 27373611146481242 18935005639278826 51024973833240598)) (.seq (.w4 130682667240987566 129973894522932134 260157084813953662 17529812498058690) (.seq (.w4 2042065940709950 193450543371062642 133352625074406582 43002022290198158) (.w4 130119030010089914 241724300749905046 94541032937653319 3203058045933))))))))
def a1 : List (Nat × Nat) := [(334,162005468244361877517475857),(1203,5760877796137737841751192823275524),(1210,129968934101135399999348779),(53,40925212895480801380907444507597504852573055852556),(1318,114852675792885823092260893),(1848,140196323418174),(1864,53499210611393053250002951),(1861,9408636685102377967645),(1275,5172640919435771621171093033033757),(1199,1900507010465827304835114372908156327192248088467439976455),(734,23295369843401533320359531127053257614085442609195),(273,87401913096348451081392747938985517063),(671,90068884554792165590786058),(745,42374274412019353827511182949871886365)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140112027398114929 204389220661009378 60731247807236018 98308131412182726) (.w4 75226062369655522 224692552055459402 8796425908325978 19075116063195294)) (.seq (.w4 249318017743519766 129973954664402562 123927297861029586 15270144432082394) (.w4 126171937865925106 130396978782471422 133772277794543866 130256546359086598))) (.seq (.seq (.w4 40889113047668850 140112027421579846 15306376757320674 97181454171704029) (.w4 64674057898232290 36243848294238274 210900312502505042 125753045516753294)) (.seq (.w4 4159751104306402 121104671030575678 42438256381202042 131101040002141914) (.w4 130113120302075510 125475135368404118 40889113055134130 775042106071622)))) (.seq (.seq (.seq (.w4 128953608969067438 9644308272974714 10910039437149038 125752852350435350) (.w4 44973622726565090 193450543371059258 133352625074406582 257485954543718030)) (.seq (.w4 236651334506185926 38499367564810966 221737630667080114 60448587447995546) (.w4 140389542394005794 140112027421576790 119521938202368994 163329521111075794))) (.seq (.seq (.w4 169944925996385974 135745192419462434 127722734728844494 128567636375834514) (.w4 123219921054666298 112246004727221618 130393908037618518 166746403828603606)) (.seq (.w4 135883889806218121 119562215205702814 108160417129371806 179515753842019174) (.seq (.w4 38492169157152386 130397940966034550 159673546161848378 40885552528430458) (.w4 42432969087451862 127723353173331662 140389924686993990 130115718671961686)))))) (.seq (.seq (.seq (.seq (.w4 140112027505462902 260157085003226082 144433143553137942 72834706186241718) (.w4 106470179989164614 31179768319643218 20485050687883050 134338027991010134)) (.seq (.w4 129130929926508078 130682615701769798 125475135368403670 128988178125980375) (.w4 170363681185140158 61012714198599718 134338027998612838 251150323849825906))) (.seq (.seq (.w4 162167011973470934 126878095015215470 140112027505462902 138982515551181794) (.w4 238761211485000411 251150323835148894 128988178192702047 170369049894260478)) (.seq (.w4 144468876553029926 119560054846985350 237497954076264486 134193974804812506) (.w4 140389924688301802 120827044440510038 140112027421576834 97567439774751714)))) (.seq (.seq (.seq (.w4 60447578121113066 92542872443620970 130678445203197550 27796631107474586) (.w4 134053752591548766 220187775645322986 241724300749905046 139127002563153398)) (.seq (.w4 89585408225808246 112803074825194198 76493339715767774 261142388986813022) (.w4 129693282916048130 125609279983783554 140392866743780534 140112027421576790))) (.seq (.seq (.w4 260157085003226082 89867381418728726 114915825087618002 60450318310247174) (.w4 261287116564270702 127723103973082038 140389924789751430 251150323849825906)) (.seq (.w4 261990773937609430 124060119651357679 68891827401458462 97604418265222634) (.seq (.w4 130115907655638274 261986616534437366 128423385603182450 257485954543715510) (.w4 75653776831221646 74242952024656610 128989732772581954 134056419799663362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251150323835145962 28538775763750390 22736511044622145 47077838759330258) (.w4 260157084897447430 128423385602920298 257485954543715510 38358342417059726)) (.seq (.w4 116743733185250351 112804745567603954 210198510638403170 169800649548170286) (.w4 70731694408578 93668716393729638 98027326637410886 127723370353723686))) (.seq (.seq (.w4 130115718671961686 241724300749905046 138986265074798070 82656064884376758) (.w4 119558989698501802 124626999561094970 134338028082239930 128149147647154902)) (.seq (.w4 61013178150328763 130537965498469898 196263467747183750 28503294936023846) (.w4 125187101871374462 231725711278669846 11893153166594778 259453526306127874)))) (.seq (.seq (.seq (.w4 139546582057159270 108299337778666750 134057936132572854 236654078960537322) (.w4 128567636375834514 261990773937606258 14007630090932082 1626338963820150)) (.seq (.w4 251150323649547842 35119777098472150 251150323835145858 179514353870607343) (.w4 130256516209643074 251150323849828466 92541209013885654 129130929926508086))) (.seq (.seq (.w4 140112027421576774 220857783131249634 126176636663038950 40607109898636910) (.w4 41447196792653358 130963373427593086 130819573621785782 128567636362730054)) (.seq (.w4 42474913951453070 206398534086760289 130397167871920494 72067649051822) (.seq (.w4 127720535588798470 257485954543718002 113787554388446658 130819753942779582) (.w4 140108110409964102 229586024260115426 84941372966508386 127298602379578738)))))) (.seq (.seq (.seq (.seq (.w4 113794117099130414 130819753942779582 140108110409964102 129662386052996066) (.w4 213436379074986122 75228012415749706 189365269262044618 138842349154276342)) (.seq (.w4 133212110917406586 140112027421575530 191303945663749090 164172434172872770) (.w4 78465292369332762 137152953914297610 152492820407324954 130397266765350094))) (.seq (.seq (.w4 129555371461774702 150381925544302270 27373568236519630 56224628745895954) (.w4 261286163012453946 133211883410493306 126315793606840022 125755665443131286)) (.seq (.w4 92257411609468130 129415978306571886 82545532735653046 60589342081223210) (.seq (.w4 108721541614078714 139543085924682138 129130569239039622 262025395785764750) (.w4 135466062496862009 109848927767566698 60589354956818126 130819393233686398))))) (.seq (.seq (.seq (.w4 128567636375837254 140108136099548766 229726761748470754 215405926497323566) (.w4 129130929914842238 140112027421576774 251149091080575702 229756962745260595)) (.seq (.w4 235950584807492630 353551021968930 228914397576496262 236653984477286110) (.w4 128567636375834514 241720624367210098 198622982261772174 97606831990835338))) (.seq (.seq (.w4 121108034045283478 140389529479483002 129415978306571862 81142538877079438) (.w4 108440088162142950 108158596001237102 43842023402540063 12884736576918846)) (.seq (.w4 157560271930986074 243690944709724958 213432097022873210 204845336419702298) (.seq (.w4 7252569942460778 41306579583698302 70383777153802 229896381645260350) (.w4 111993761281018910 0 0 0))))))))
def a2 : List (Nat × Nat) := [(145,15902241948547008307315),(181,427437026883595529826564603967630544838685),(521,84910807538770296842142029798416162845),(1206,86447604946289520644694023),(1687,58337090916428684074524701),(273,3501606321570061769332289471735813318067331079),(1275,14278928470058085081203),(301,1148488281441542173),(1516,40925681288729305356019677774009978347399879712797),(1861,77078318781012884540833821),(1676,5172638427234641056269240325865548),(795,168707990620609102054249302694952457019694798030335986644682866958206525576552233428043500343670225746509319383523335)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 81138157853412461 260157084879095486 236654083257731646 261990035203623090) (.w4 130256533392002670 42436302201362546 111999233198985102 200341852746618021)) (.seq (.w4 129271310872025382 220187775570609374 241720912011397482 226559836309227262) (.w4 120688909674547953 175855183377799926 48487936862391934 130394603858890758))) (.seq (.seq (.w4 128145338005262038 260157084983168630 129415978306570814 126178535047365814) (.w4 209667257661459582 209631605006997521 64535373403455854 7252569942460158)) (.seq (.w4 4153287112197502 634154107209154 56085604949098510 130115890565023274) (.w4 235948789597408906 220187775645844738 100136018017983638 111960857541680406)))) (.seq (.seq (.seq (.w4 129975354844974678 229937248440749966 90989764863006625 80856004359294282) (.w4 91693473805438302 61011537413343598 50601700665790074 100138307329134114)) (.seq (.w4 127722687456676990 140389924789751430 125752856532946518 78324383052930274) (.w4 45110331664177714 257485954543718018 251150323649547870 84943016795019990))) (.seq (.seq (.w4 251150323849825906 60732823018904278 190632847210518046 50602400705347634) (.w4 111960853242121850 261985224942489090 126315793602775614 128567636375834514)) (.seq (.w4 45107660071046770 257485954543718018 262025395785764750 230177113548725257) (.seq (.w4 125471381561609958 33714236996387734 50596503641068974 41310707119492814) (.w4 133634099978240002 159670531101888202 250725547049944202 257485954543721750)))))) (.seq (.seq (.seq (.seq (.w4 236657751169109634 17106701409295062 119980926316416470 64533655363848038) (.w4 139548421359994622 128989887477649738 31179768418733502 189226735091390930)) (.seq (.w4 32300514280279694 774058345169402 33714280177534506 133212020849446382) (.w4 134338028011065046 126319117908250158 130256516289859158 260157085017905266))) (.seq (.seq (.w4 251150323649547870 124062399405464278 126456423660068074 97322951970721418) (.w4 205977060356066446 130396708301113710 260157084983171654 75650087339625922)) (.seq (.w4 261140254437608162 130113103037663854 241724300749905046 65096977908735254) (.w4 82405241925868782 130114675118376630 241724300749905046 234679897341597407)))) (.seq (.seq (.seq (.w4 43699713880163450 128991395017982350 130256469045746246 60449742805866610) (.w4 257483205730835710 261989120378734694 260157084817624670 47119251067178894)) (.seq (.w4 127442200312876357 775428662035846 3729678883028994 128424291733674482) (.w4 60450417115729466 127582503978867966 236654010340804710 220187775536139862))) (.seq (.seq (.w4 36666082227723414 129414406348014906 140112109021889718 75689579669822434) (.w4 128708678716955989 75229846267301354 84800115855264470 250586596389095526)) (.seq (.w4 36666077944941818 129550294732177774 98026690850789086 120826000886924982) (.seq (.w4 130816790479445270 220187775645325894 241724300749905046 97989772516068854) (.w4 258188701482290486 125752869428727342 128847990305135842 140112027421574326))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146970902392413154 130397086273438346 171775621615655086 62841257793228654) (.w4 119842230036008586 60308803584722802 97884767896405678 133634310471224042)) (.seq (.w4 126319117908250158 74946636122099602 130113103037139522 140109948656753814) (.w4 201999788620323810 37086971854916070 117593878924298218 143626865448388550))) (.seq (.seq (.w4 60308803584725778 130819393172080630 128567636375706182 125755665443130938) (.w4 128849137077656802 140112027421574326 264202094866275298 89301864230618334)) (.seq (.w4 128987039922457062 86625768838993530 1484884140429162 130400268947885478) (.w4 97467499126132202 189366239997004494 130259767581411906 124912460279519346)))) (.seq (.seq (.seq (.w4 130113103037139026 241724300749905046 258751531122858163 252554760749778314) (.w4 228913452678319742 88456236709514842 125053262191987174 97467039478779486)) (.seq (.w4 128145569976355534 260157084983168630 130113103037139026 140108106055490710) (.w4 187083204001340118 60448587413919298 127722262218348950 128567636465487494))) (.seq (.seq (.w4 128847457901678070 106475767704650934 241720912010348334 131101223575067618) (.w4 129408122728683794 94085873682947270 36243865439509690 133214820940055570)) (.seq (.w4 74950651913899734 257483205682859598 222478161557917582 41313344229412729) (.seq (.w4 130682667240718338 133634310467553898 42436284851490310 251150323849825906) (.w4 138845530806393558 43840734838985558 128708391034880422 88456236709514842)))))) (.seq (.seq (.seq (.seq (.w4 129411936737888742 97322947655701218 86627886431015926 17100723707907666) (.w4 125755665443131102 42436284851494114 251150323849825906 127444578613566166)) (.seq (.w4 75610864029778 73261771927520974 133214211273197590 140248761998184150) (.w4 138982021521280582 130400569374611962 262271295430792966 125755253091011278))) (.seq (.seq (.w4 42436284851494114 86627890661363294 251150323849825906 128677253694560982) (.w4 37084729881987558 140110889255374450 171734966561610722 124624890782747918)) (.seq (.w4 69596661773436950 1481680064419450 129412100052290982 189368597832341254) (.w4 222438244019014210 125752869428727342 128847457775721698 140112027421574326)))) (.seq (.seq (.seq (.w4 225784905188711394 202454826342613458 98870312651528078 60730693746100210) (.w4 139546929919755950 129133867675360582 130682697302085190 71629446909582)) (.seq (.w4 74949500857556166 257483205682859598 106471975251807750 241720912010348334) (.w4 53692985143172066 132512228857546298 238762697376995690 85220498541976138))) (.seq (.seq (.w4 220187775645321578 140111546385763806 53555267063094242 56085763863285338) (.w4 66359901401060974 190210664782169294 85922154403923906 262550043184535914)) (.seq (.w4 60309035485693810 60167748088563702 98308122822248134 237784041908538082) (.seq (.w4 130819393283359762 128567636375706182 260157084983168630 139401317708795310) (.w4 74950621731554454 236794889468841478 121108588129619582 6731))))))))
def a3 : List (Nat × Nat) := [(799,77077913362503818263224435),(1652,90068884554792715011055626),(1676,328069091987604400435585858054741596135454),(1463,9408978992762946166899),(301,140196323418141),(1838,77075994522784794528931882),(1580,9445881463367453794351),(1682,1575596252684862856425115273836306694060771627020849635356)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130118596292844105 251150323649547854 225785343290055382 93805502511645158) (.w4 139404483198519874 130682667120264342 133210320005565802 257483205760978646)) (.seq (.w4 140105464710372578 262798864626162658 31180339632082338 8796713675068558) (.w4 249316982494134294 93805523987009118 133352603562609218 257483205768449766))) (.seq (.seq (.w4 42436285023981046 251150323817188930 211599764176214742 131096994033501078) (.w4 36663140310391726 134197264749363686 251150323835145962 128006395728174306)) (.seq (.w4 64952285979646539 140389542562042678 257483205763075670 128847294692920822) (.w4 241724300749898934 44830849548850375 228909582832436650 251149902827818702)))) (.seq (.seq (.seq (.w4 4017410649067062 13440432285752050 159670616914330758 138845587591206086) (.w4 220187775641786874 129133867772091542 140110957973144198 67666774034422754)) (.seq (.w4 19632886119865517 139408481805730970 133211780209384750 220187775641784022) (.w4 128853109953469590 241724300749898934 18512727702867510 224833448517895490))) (.seq (.seq (.w4 11892569073713266 40743913048309770 187115363528934526 67628608847420718) (.w4 236798823752342862 130256640848891598 260157085017905266 236657248566971982)) (.seq (.w4 128423651933883990 241724300749904050 69882496118725195 128987027037687034) (.seq (.w4 125756966858065674 22730399422029026 130115495421087298 60450417071037590) (.w4 241723862654459134 237394608746729358 127441775040333281 224832009672004578)))))) (.seq (.seq (.seq (.seq (.w4 774419118360062 166422193800937474 128145552846950258 120823827608833526) (.w4 13447415942679894 222439519708319350 128987027037687034 237360085695664950)) (.seq (.w4 236654078972202902 257483205763599942 185148135299549206 130682697224490574) (.w4 251150323835148874 237360085695663522 236654079062118018 128567636375834514))) (.seq (.seq (.w4 251150323849825906 202141445178989270 130819754078966818 129130929926511174) (.w4 260157084897447494 120827040065326670 251150323849825906 60732823082998486)) (.seq (.w4 189651073530928434 69884128058218250 128987027037687034 120124980435555126) (.w4 120831103121164310 140389924688301622 257483205763075670 42436285023981046)))) (.seq (.seq (.seq (.w4 140111396060730510 61965214612659170 91694783719999218 128147816253427014) (.w4 193134984559136162 217370886938626034 224832009803730190 152348333303202026)) (.seq (.w4 120124727093690750 78325542664472598 140248804953098178 220187775645322822) (.w4 234687701196676246 185144106771091010 128847101291467810 140111396060726454))) (.seq (.seq (.w4 130960478714928098 89161125790063174 97890630560711062 72693504804327034) (.w4 129832585879297350 128142602020261458 257485954543718002 42436285023981046)) (.seq (.w4 129413770779364930 241722170437343818 61967387874889614 120121308372862706) (.seq (.w4 100138307171322414 78328377443161306 130119515424360386 185148105295600790) (.w4 128847101291469162 140111396060726454 263644208679295970 13444375185525090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4153390277267694 50603010528444430 120967850650174114 130117466839125362) (.w4 234681057007439350 129413770692467270 43423049344686666 130259333788277098)) (.seq (.w4 251150323849828466 84518188825811670 145738322904682074 496818198349298) (.w4 41308164491251578 50595129451813494 130397266565471550 133634310492720494))) (.seq (.seq (.w4 42436284902870534 236794773552699918 228910849976241794 220187775731306050) (.w4 60730418881698966 60026374974146234 236654079076798334 251150323730288198)) (.seq (.w4 127445463408810710 212865453318671682 168395125924236906 128708412504607698) (.w4 196683610037227090 127723061003616662 130115718682972050 125756803693219446)))) (.seq (.seq (.seq (.w4 128424253176880354 236794773552699570 60731896366306338 61152309256062650) (.w4 236654079076798334 251150323730288198 161747698607135446 56088143275163766)) (.seq (.w4 50595129451807894 133634310402022718 140111546385763846 129798794029636578) (.w4 74665174155985950 84941076681394902 120969010280992378 139543068744288998))) (.seq (.seq (.w4 236654079054781450 130256516289859158 260157085017905266 222439519542775374) (.w4 140111396060730510 185180884594007010 224829698912355877 112245192960839250)) (.seq (.w4 133353810555899514 134197281932775122 130256516289859118 128430120222005362) (.seq (.w4 181344241743239346 4012725675295058 2185668201743798 71629446909582) (.w4 133212110917403774 42436284902213406 351927706652558 185144016518317190)))))) (.seq (.seq (.seq (.seq (.w4 181382664625527366 23718246179608993 13440539779727450 138841533026604066) (.w4 41306536587890554 40463271295254538 185144016429322682 128430120202735198)) (.seq (.w4 127723348877973682 128567636362730054 257485954543718002 251150323649547854) (.w4 150946240351804118 127722966693385842 128145406720413586 260157085017902706))) (.seq (.seq (.w4 65235075121482886 241720912097381986 108301681774140386 172757489675339446) (.w4 63405281649559478 129130929917726254 125756803609333318 135461127594646754)) (.seq (.w4 71629446909582 236653937256367230 106471975251807750 222439553983121214) (.w4 202212250988777358 69737381910483757 156012202509142798 106469900846439726)))) (.seq (.seq (.seq (.w4 127723061003619922 130256469045743238 260157085017905266 222439553902513742) (.w4 131101104435040142 40462030088114042 126319117903925690 133215409459108834)) (.seq (.w4 196262179167441091 121110778571726126 257483205758879794 42436285023981046) (.w4 351966130016142 41310707119490182 126176030988632066 133637909680167494))) (.seq (.seq (.w4 121144399578340054 117310045983018041 153898309800364814 127723529387315538) (.w4 128567636465487494 42436285023981046 251150323817188962 262866577907718870)) (.seq (.w4 130399272488075325 128992769406081006 133352530601119090 257485954543717934) (.seq (.w4 8233506200686178 40743513620021326 139404483107426694 159667915342283926) (.w4 133634100146933250 128853191499779786 150983805132801206 0))))))))
def a4 : List (Nat × Nat) := [(1875,505118226266866806006302777354),(1580,140196323418159),(1867,1148530614183395443),(1072,9408762785891944562705)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216634786602225857 128425524605684682 127727291594510530 260157085017902706) (.w4 222439553902513742 262869820715896718 61295585039816225 148550456983619254)) (.seq (.w4 140248804927803294 130115731557388182 65098465101159574 258751246559714274) (.w4 124625449158905454 98025685792655630 61715426677033254 129130930016292486))) (.seq (.seq (.w4 65094531022917110 74949500865677654 128424876066934386 251150323649547854) (.w4 57357416782076630 129977575345822918 124625449098612746 140248804904998434)) (.seq (.w4 125752869418373014 65094835828366562 74949500865677654 80997446255578718) (.w4 71709669514219086 130119828911883958 241724300749905046 494215493621675)))) (.seq (.seq (.seq (.w4 225815011627309814 129978954130589122 259174194444697602 126456921933549186) (.w4 120405489154069450 82685110564095846 212165713116596514 108299397904665450)) (.seq (.w4 81559219265800182 128425245252849858 140389924686990894 130115718671961686) (.w4 125756803693219446 112802391969438946 65094835968088426 241720912097381986))) (.seq (.seq (.w4 94090979344227298 251150323849825906 63267257421634262 263957108720208190) (.w4 130256516246081154 42436285021493362 251150323817188962 150944703864838870)) (.seq (.w4 242844088837117867 84232969526382202 97319975345917410 120826004942159998) (.seq (.w4 263953217514181206 193025401737380222 72834165018530614 128145338079184566) (.w4 128853109953465970 130959980378653878 222439553923619398 262834245408457938)))))) (.seq (.seq (.seq (.seq (.w4 140112027505462902 130364604615957474 145174702899140018 208510648611311194) (.w4 192743956738805354 224835548731872122 11892569069913598 3729678732951574)) (.seq (.w4 82404790988640854 261142358922035254 126315965392951006 112809036280958522) (.w4 222439553923616162 236654083265990514 262834245408457938 71428065854033526))) (.seq (.seq (.w4 213149178944620618 257483205682859598 120865694965370766 101122941347762977) (.w4 61297595219250014 82827883866425006 78045798580029730 8235683600864622)) (.seq (.w4 263953161678422354 128989595428786410 213150716489304114 138982876218066130) (.w4 122797455117717362 140392866740899534 220187775645322838 128853109953469590)))) (.seq (.seq (.seq (.w4 222439553968047286 228917189404200846 50602399657729326 143488473004969594) (.w4 228916244407586310 60731698781953326 130820101908661946 128004686411405894)) (.seq (.w4 83247519414815338 257483205850500706 216426449558638478 127723361755665961) (.w4 150945214928326242 129130569239039622 128853028353149546 241724300749898934))) (.seq (.seq (.w4 130394827223897643 166848254667069626 199640093815669770 199499532359765926) (.w4 216388073922303726 140389499486538346 257485954543718002 42436285023981046)) (.seq (.w4 228916313126407302 70723106963791150 98869934609599650 61294494096885422) (.seq (.w4 130820101908661962 140108110409964102 216422979216284642 191758648374264577) (.w4 124629937334715446 263957078637876990 139405324938579598 57351361911653526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 129409677708953130 133634310499145734 128145338005786338 257485954543718002) (.w4 42436285023981046 262834245475044962 60589342092233446 236654078982164350)) (.seq (.w4 251150323730288198 94089321553435350 150945214928326274 130816790478921006) (.w4 129130929926511174 140112027421576774 150625593143794658 91551572330224938))) (.seq (.seq (.w4 140389924688300578 42436267721559638 120127304075119218 241720624203368118) (.w4 211008701575794574 257483205764386042 211078425001136014 168290474742452909)) (.seq (.w4 223004548413591165 81702091348444822 79028259539326450 127722404063547158) (.w4 140389924789751430 220187775643881046 112804908739792446 140112027421575842)))) (.seq (.seq (.seq (.w4 102710846557067990 144611890431726213 140389542480384542 95775303357501014) (.w4 241720912130018930 176525341164111674 193451136074713170 26952068686349490)) (.seq (.w4 137295735760946186 130538175948460374 207941449414022250 262692726258601594) (.w4 71568030147218734 262833699902654126 133775052252454194 126315793606840034))) (.seq (.seq (.w4 42436267806887542 98026175414081898 120122987617651746 130960482914340258) (.w4 60448974055345746 94089322549938446 130682615701770134 128570917721935762)) (.seq (.w4 241724300749901398 239046589408185818 128568774609800770 138981141141589622) (.seq (.w4 22025543750061942 130963489287766030 72836931006306886 257483205719295670) (.w4 213048749838110606 22870355248480853 257901462464042918 129837589389574934)))))) (.seq (.seq (.seq (.seq (.w4 128145338005262038 236654083266252654 60448974055345746 129556715794925838) (.w4 37126889393950606 16399789465341549 8655731569531126 247346249601581058)) (.seq (.w4 1900366283346194 130396708390768194 130256456158219982 98026531940538482) (.w4 138982515440422230 173040678490803850 130114296974346262 241724300749905046))) (.seq (.seq (.w4 16395919692697875 189929206941287442 250585127497567810 89301434747526458) (.w4 153757516378214014 130256400327839434 94084306017654898 130959898761693922)) (.seq (.w4 72836931006306886 257483205719295670 95497762689322894 228913066131129374) (.w4 140388516012691326 140248895263018610 129130569239039622 116080620361289614)))) (.seq (.seq (.seq (.w4 191090085070837045 191055059841522841 220187775579393662 138983928583488694) (.w4 258468333922487946 129838207830392938 140112027421575834 259347844445182946)) (.seq (.w4 54115842779844169 113367850182186210 111112889273222370 59469618376023270) (.w4 22033330526294258 70383827355294 237783857344217878 133634082835598954))) (.seq (.seq (.w4 126315986879975130 128288940233526842 139263986113643702 72836931006303882) (.w4 206817997674186422 257483205774084722 236654078972202626 116042008491658822)) (.seq (.w4 241724300749901410 242564074175765707 166849903945780542 156156165524229922) (.seq (.w4 127722704587918422 42436267721559954 257483205730962882 63268877855952782) (.w4 151930665071582419 145178753053558858 27380697915526330 141524994))))))))
def a5 : List (Nat × Nat) := [(579,2441091202747179123),(301,17113809011),(1195,1337052623015844546525720445052),(824,9408758298235840127021),(1357,5517095215961424987184114367053832),(1842,77076548132297880261066867),(1844,5172640919436878691552635451957363),(1079,2371728450286373607224308583000722124878689291427349337177717575112777593154058423810523170868265969334345735)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191055124166017129 128430880312854166 129556771753237674 42436267806887542) (.w4 88174370832718186 130960474367527650 60448974055345746 94089322549938446)) (.seq (.w4 130682615701770134 128570917721935762 140107710978788950 205939411797089250) (.w4 116042008532552354 241720624367210098 234507382480244622 147007975271367142))) (.seq (.seq (.w4 188236504540708866 84798255893385394 133634314798960098 130115748734635738) (.w4 129552665561466038 43283999778738030 257485954543720810 52467275624681358)) (.seq (.w4 4573987705656285 129831159909778202 68893725790375498 97322951873203690) (.w4 134054268108735954 220187775645322986 241724300749905046 139124665898176062)))) (.seq (.seq (.seq (.w4 52467120893923190 115481605416490509 113086031620674426 112522214056331990) (.w4 120121046308031606 98026995787435202 206821708579931830 130819393196594910)) (.seq (.w4 129130929926511174 128290078399729222 116041991313228982 206856300350476174) (.w4 128426838722284681 4153437526230530 7107468648185878 133915703793221814))) (.seq (.seq (.w4 257485954543718114 139124665898176062 130396708418031242 241724300749901386) (.w4 27091968681346563 89299751106053790 125328835817311794 113648491907714506)) (.seq (.w4 134060427026565858 257483205762682602 228913512726597182 251150323718098510) (.seq (.w4 130960482914343638 22733022517500486 126312860245099222 129971570976820858) (.w4 257483205765040710 54156125484945294 97181286656838381 129269678798213474)))))) (.seq (.seq (.seq (.seq (.w4 150098500668558922 19781535026190578 54113566423580962 93664765023551954) (.w4 130113910487976518 44969615446183486 2048551428886134 116041991384141406)) (.seq (.w4 236654083265993066 251150323835145850 15977585567760675 50454885661217242) (.w4 70392366832370 188236504496013426 128426903092138618 10207284063963514))) (.seq (.seq (.w4 133634319094058618 44969598344433370 2048551428886134 116041991384141406) (.w4 228916901650173838 236654083266253974 22875586496069923 10210715703379366)) (.seq (.w4 130115662842236622 257485954543715582 128851482164265018 140108123388316898) (.w4 253785188560739298 10210750144253046 2048551345000034 116041991384141406)))) (.seq (.seq (.seq (.w4 228916901650173838 258613022570873123 129830726004442122 126878095126629970) (.w4 103094193968452482 129972880936864786 130395136296683206 60589354956952558)) (.seq (.w4 130819393239063598 129130929926511174 130256516289465926 130676053110364274) (.w4 241720911998291534 253862908999568518 133352689397077221 140108024615997146))) (.seq (.seq (.w4 179552836581006306 82227689005188165 78747759561082542 59324817965649146) (.w4 492957048706030 43278330521261486 130115662842236622 44969615446183486)) (.seq (.w4 2048551428886134 116041991384141406 228916901650173838 253824056830263586) (.seq (.w4 113510201607690822 100558780174371846 207101298114497326 129130543343927878) (.w4 130115787350150278 241724300749905046 162342035040666183 49752529651173018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46373008856252710 150378008458756222 128430875909489874 128286131321245386) (.w4 220187775566021814 128851482164265018 130960474408029410 92538865112914502)) (.seq (.w4 10207447271409574 130115796098030186 241724300749905046 169799799039630543) (.w4 259450339338683282 68894833894428270 130963493678287194 206817688370093102))) (.seq (.seq (.w4 130682615701772870 251150323718098510 352815649888982 157844233612368822) (.w4 7678080833490802 128989874600870254 95071087760182882 206817576780630694)) (.seq (.w4 236654164849004110 220187775645322758 241724300749905046 95498260792511715) (.w4 140112027421576694 147534384921779170 216527669033897206 126459700807407318)))) (.seq (.seq (.seq (.w4 3448813644615290 59324770512470062 112807382721961250 36241013621198418) (.w4 128567636364038874 257485954543718002 140108157574385214 351966156882258)) (.seq (.w4 139404723625460870 133637909680161942 78243759328970 116041909735851134) (.w4 59427516005947974 128426860319671514 250586914157041570 99293804987353814))) (.seq (.seq (.w4 263251316772768482 129973894546005246 140248899437134858 128145406720413590) (.w4 257485954543718002 4015006334783038 138979513144247970 27095791369391994)) (.seq (.w4 133212875434430058 157841184172347114 159667915342283926 241723858345856514) (.seq (.w4 59785912665706198 97608704596840033 74945704114064962 263251316772767794) (.w4 59746995937020174 134056419791015402 128290078399729386 27377717246756022)))))) (.seq (.seq (.seq (.seq (.w4 139401725609312370 41311269762175390 206821403624935126 126176030988632066) (.w4 59785625005657314 18228109792185945 43699056827767538 3453005650267558)) (.seq (.w4 130256516286580982 2745620121196658 138838775655891058 41310707119492974) (.w4 236654959347564546 128427023435238918 2786942235250574 128708416724074677))) (.seq (.seq (.w4 130115632735914474 140112027505462902 40884255406228662 41310707126702470) (.w4 126176030988632066 251149902923631842 59747129218502358 97603735247029475)) (.seq (.w4 42436267642789178 159667915342288630 94090233061117442 60449742933134962) (.w4 241720624247408910 129375400642023310 14851741478622922 129690083010484526)))) (.seq (.seq (.seq (.w4 88457327630159434 97325163782408678 98026123918908730 94085499955382122) (.w4 220187775645322830 130676052990041238 40602771847974798 41310707126702494)) (.seq (.w4 133212111033667078 159667915342288630 241723858345856514 262408995202238114) (.w4 89165232699935342 128426894581635478 124207763415302538 130115731557387822))) (.seq (.seq (.w4 128290078483615350 135323370815292598 251149902741704570 76680322682582) (.w4 116041909735851134 123921181935606342 209491669556494794 84937662060891770)) (.seq (.w4 130119816071550686 130682615785655926 40743513620025230 41310707126833002) (.seq (.w4 133212111033667078 159667915342288630 241723858345856514 97994763081417162) (.w4 130119777387218614 130676052990041238 76680432521102 243238014))))))))
def a6 : List (Nat × Nat) := [(384,699662919385940928583757919643108913684487),(1275,4137968127890670447707068024856588),(824,140201423765619),(1469,282591602663539),(19,53500280698196312216305692),(312,1148519618127487008),(114,140196054982684),(424,140196054982689),(1463,140199611826291),(1855,804738101493302142105891528776)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116041909830357433 59744406209239622 134762485586695902 231586580133648366) (.w4 130397236596378742 1624466203415126 128286144208768558 40743513620022454)) (.seq (.w4 129414406283007734 92538865154067054 257483205765039330 41310707008475022) (.w4 126176030988632066 251149902923631842 16118507828350678 205970489001154271))) (.seq (.seq (.w4 93945097538702958 206814230952873458 11893282024656762 126176030988632066) (.w4 133634310501633250 257483205760981574 116080620361289614 216668668501626681)) (.seq (.w4 231585381870012218 22735261325659294 55244075071245858 41308160085528442) (.w4 101543341241466890 228914397588295434 133915798365867722 126319117905366758)))) (.seq (.seq (.seq (.w4 128286144208768918 59043359989632566 116039865304157302 220187775537185974) (.w4 140108088816901270 139369819595807714 195273267362595990 43419072296191530)) (.seq (.w4 133208082258398722 126315978289778382 220187775632213262 140108088854912150) (.w4 10313542773971938 139406119399130674 236654164864997882 130256086715796998))) (.seq (.seq (.w4 251150323849828466 184756919596686038 224692354539526285 10345723706671378) (.w4 70375187350822 165163008173473918 1764855878324078 126315961109382354)) (.seq (.w4 59040765906193978 14007161849580770 257485954543717954 184760514678689678) (.seq (.w4 55944721479435809 159670075748712458 129693562093771114 148130155803380286) (.w4 134197281932775122 45532483876887110 130256086728511098 241717931422718066)))))) (.seq (.seq (.seq (.seq (.w4 93418341388062606 100560158901736225 99714479961738174 113509042874943150) (.w4 127302777098800286 40743513668388386 133918706083106566 236654078960537318)) (.seq (.w4 128286144208768914 102108473080614454 116039865304156546 130113103122206326) (.w4 241724300749905046 128987027162831403 193025255657246306 64532104962705718))) (.seq (.seq (.w4 92255345706733194 142219181311987582 130819380271715534 128567636375706182) (.w4 102108808150191678 116039865304156546 130113103122206326 241724300749905046)) (.seq (.w4 125611990162807338 99997041511535059 125472652907318598 128004660641205806) (.w4 116039865304157302 42440210586865270 178146140385385174 100137138993302569)))) (.seq (.seq (.seq (.w4 178107258122997770 109708469301742926 139543064448796458 187396305915415706) (.w4 236654078960537306 128567636375834514 85641877767523902 130256086728511098)) (.seq (.w4 257483205682862194 178145852725989262 129552356439167509 119842157012523558) (.w4 61011537401415982 98026660765304502 128706728845052618 129412078356994290))) (.seq (.seq (.w4 127723237170678330 45532492465901462 130395896503799422 235668894987781778) (.w4 20196664957799874 5418721918910478 178107485601595410 133634099965005690)) (.seq (.w4 55520941314739914 220187775673637218 241724300749905046 92150720328436962) (.seq (.w4 137856319134829893 112242061945408582 130256086728511098 241717931422718066) (.w4 192847784551976846 137152824999349418 125472652815175694 129130929914841658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 130396708316843582 235668774728697490 178107485578661314 133634099965005690) (.w4 55520941314739914 220187775673637218 241724300749905046 92150720328436962)) (.seq (.w4 114635973644326705 128993164597856746 64530112069046550 137432968566998834) (.w4 27374702187844550 228629744197894482 93386515564007890 127723348877970882))) (.seq (.seq (.w4 130115731557387782 112239948823727678 130256086728511098 241717931422718066) (.w4 93418341388062606 112946041433168849 120263214042385098 60450945375603874)) (.seq (.w4 60589329262905022 236654078960537470 128286144208768914 102108473093197438) (.w4 116039865304156546 130113103122206326 241724300749905046 170362732011884491)))) (.seq (.seq (.seq (.w4 61298153430255146 66081153550585378 142218979402123002 128285980974844290) (.w4 116039865304157302 125609503494835830 129410940309800942 130114657815300714)) (.seq (.w4 241724300749905046 193451479701164503 493867590026438 133350464633503746) (.w4 130256400426405594 251150323849828466 224375941050211030 18367034676412550))) (.seq (.seq (.w4 498948503175930 159667915380293634 133072494349321642 134338028011196110) (.w4 116039448690104902 42440210586865270 241724300749901414 55241021253779979)) (.seq (.w4 41447196814935170 128423518739566458 93805502511649238 93383255652371042) (.seq (.w4 133915798365605362 130115662938050278 130256086715797046 251150323849828466) (.w4 3415734916684502 18085336472420454 147810100251660138 3170521352047110)))))) (.seq (.seq (.seq (.seq (.w4 130115598338163094 112239948823727678 130400268820090434 220187775632213650) (.w4 4015294097595542 138982506774069258 40462030088114042 251149902923633082)) (.seq (.w4 48382577033809622 249182790747360849 2745074704911970 127720746006942294) (.w4 128286131323342422 130256086728511098 93380618696202354 4018004312919618))) (.seq (.seq (.w4 138982506774069258 139404482985661618 159667915342283926 133637909680167494) (.w4 48382581227723478 78745667784218585 129551428784686906 48347078906286162)) (.seq (.w4 131097522516594286 4015272725385070 70379520067010 228914397488022662) (.w4 133212553228914254 130819393233686230 128567636362730054 112242061947244090)))) (.seq (.seq (.seq (.w4 130256086728511098 128424253296679026 127304435057627022 40745175816507507) (.w4 133775056606922158 51197146412292678 196682489068325605 128847101292777342)) (.seq (.w4 130820084840857694 130115731557390918 116039865304157758 43421365682767030) (.w4 257485954543717954 138844909102763918 27095927784050542 134338023708232170))) (.seq (.seq (.w4 116039861009321586 257485954543715510 133212875329703822 133637621838451078) (.w4 227468639751704070 139545323604478138 60448613173103782 127723701032520426)) (.seq (.w4 129130930016292486 84937924052717126 130256086728511098 257483205682862194) (.seq (.w4 152672367333674894 23159084316561001 140952561228387134 200060738556727198) (.w4 139545323708290662 91411522086178126 134511690709403314 0))))))))
def a7 : List (Nat × Nat) := [(824,17113776243),(1674,9408542118856052277308),(1010,9408695249491733856371),(1210,14057567465296596443146),(663,140200484774003),(128,673482906722580078169847635975),(1052,77076031411762195092439085),(363,517975537114251308),(1846,45198924455501199757040762313727115271),(389,286989649125491),(1084,631406850801156663264382894097),(955,1387117481314416012810392572185827143074393165334617590289049576428892579579055024744266481498445563369177609409096982542)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9642362697617133 227082928997599966 54821909697334862 3870283077452070) (.w4 157841334712729706 27656185754489246 236654078966042314 128145406720413190)) (.seq (.w4 59043359989632574 127300977462021238 130115787392223598 59184634354142890) (.w4 257485954543717602 42439729579364238 140671343950204475 201752573382037782))) (.seq (.seq (.w4 75931394784302826 81138157882510682 61152292024813262 127723529198962346) (.w4 128567636465487494 112239948823727678 130397232262744670 220187775632213650)) (.seq (.w4 140112027421574326 3979505394457570 130960143724380170 129409681875340994) (.w4 59187335959482482 257485954543717602 42439729579364238 128849828601827443)))) (.seq (.seq (.seq (.w4 131101559734211962 40885913386815930 353130102063222 56085596359163918) (.w4 133634314798958122 130256400426405594 251150323849828466 33710559588621014)) (.seq (.w4 215404801280116486 210335232319228090 60309490666247914 98306980361472254) (.w4 236654078960536290 128286144208768918 59184093219720310 42439072336776418))) (.seq (.seq (.w4 251150323849825906 47787237625404118 27936410772635830 138982270642619138) (.w4 134056527269531498 257485954543718122 128989870304855222 7290541862621070)) (.seq (.w4 120264377938153749 128853105548136074 352911031599346 89862559320313446) (.seq (.w4 97323797950171626 124766375631981270 128567636465487406 59184093260090994) (.w4 42435893994655358 140112027505462902 8552652353510370 60169530643651173)))))) (.seq (.seq (.seq (.seq (.w4 72200573224086 145741114521227134 234679789867304146 129267466926100050) (.w4 124203112022478434 97464526842956154 130819573621787350 128567636362730054)) (.seq (.w4 59184093183020606 35117935506819678 129692337887317614 130534280415609822) (.w4 130253840513566350 140112027421579378 144431876640807906 119842229969557678))) (.seq (.seq (.w4 60448587403299366 129971098504727262 129409192168328782 236654078960533746) (.w4 128567636375834514 130396708317105778 220187775632213650 140111546303585430)) (.seq (.w4 148127891195796450 133915639486414874 116039448690101990 140112027505462902) (.w4 170399209183976418 128850352574108349 129415767970353686 138137596533216034)))) (.seq (.seq (.seq (.w4 210757444784295758 187397220697706298 113930654118254714 67063936587205430) (.w4 60168581305403102 98308122822248134 158686335017356002 10766583266479994)) (.seq (.w4 8233978478395966 492600536924498 56085605001134082 133634310592857642) (.w4 126319117908250158 128286144208768918 112239948823725326 170365343236819550))) (.seq (.seq (.w4 130256086728511098 257483205682862194 112280708175695758 355900327270641) (.w4 128852362631908966 207379444396787222 114352222300080854 128285645990859982)) (.seq (.w4 93381125384111374 59184093299280258 42439072336776418 251150323849825906) (.seq (.w4 165301395341941462 64530056178894534 74949041315973866 33569848905109102) (.w4 8518567300367334 170365845732658294 130119030093843038 130256086728511098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241717931422718066 6511959854878606 7953126451384170 128704607239082498) (.w4 206397670739478602 129412078529087854 33707652841803342 130397197947833842)) (.seq (.w4 116039861009319570 129977790093788342 95775814561893006 128989848930553414) (.w4 95494348197137062 251150323849825906 6825920773692118 206429560948588546))) (.seq (.seq (.w4 6544488633930941 7953126451384170 13159129299358210 220187775648075338) (.w4 234823400692319414 236654010211307106 258467324504903254 257483205732273770)) (.seq (.w4 125756322685718414 206813741291995278 63265758408444510 98025505384109298) (.w4 6828046749469382 129130637858114154 59043360066702918 51021288830340610)))) (.seq (.seq (.seq (.w4 45532483947922978 159668375028436710 93385634978268286 116039865304160838) (.w4 130113103122206326 241724300749905046 12885548513134227 206393212570764946)) (.seq (.w4 234821734175674810 129552794489651202 95774787934557942 128002135168060918) (.w4 130115783016254690 134197282047989874 140108093230619206 31005290751794146))) (.seq (.seq (.w4 134338027920753114 42471366314364906 125612144887010585 248332254045474262) (.w4 127723370353722226 220187775763943402 352215352413690 60589342092231838)) (.seq (.w4 128567687906660222 42436306334060118 31740648104067294 126316150002614278) (.seq (.w4 236657227176677078 12216353955057550 190072877976325761 129130543364899686) (.w4 130260403249024582 140108118997407858 236475100263291874 130678715946437074)))))) (.seq (.seq (.seq (.seq (.w4 125609237032669166 135603814906659702 128992211085497478 125750060423908970) (.w4 42436306334056794 142360842232333566 55662915818162474 60587495235978118)) (.seq (.w4 139404740683302042 133634310501898746 130819393234210534 128567636362730054) (.w4 130256327431360490 251150323727276146 194253157863725782 97748488596558134))) (.seq (.seq (.w4 98166917186128914 61152292025862402 127723529303164602 128567636465487494) (.w4 65235667926060942 264204182072794082 124204817096573794 129271310921436542)) (.seq (.w4 160237127542442714 130817829817748194 130256486236101190 241720912007469170) (.w4 251148038816730994 16261696672991550 24840289147748362 124345490255711870)))) (.seq (.seq (.seq (.w4 62981346861845886 130399255346874606 218216858152278378 99012450353747458) (.w4 78046434214742270 129410820007203126 33144698684116582 140389542434243518)) (.seq (.w4 220187775639555670 129552695591636474 128987022742586390 140112027433894938) (.w4 144292122699963362 779315419745814 101263751759465306 58620176832598194))) (.seq (.seq (.w4 231446718799873230 112662281639497338 254952009820343070 80997446168680282) (.w4 140392866743782958 257483609490001494 65235667906006646 251150323730679978)) (.seq (.w4 87615358411840214 82409296447998238 65237875370428438 140108123247808082) (.seq (.w4 206503130549656546 254952082687854886 189225472310052930 78044986876167798) (.w4 257483609490525742 184651382 0 0))))))))
def a8 : List (Nat × Nat) := [(1829,2089075),(301,11585073224685493370891),(55,869257953960763398),(235,7120961161047744929821),(1408,415045667728417176785979444140327484382750753047171547018556528200635033214754823)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 65235667906008577 241720912010874450 74381971467377634 143485114439243618) (.w4 206536449748176650 82544763962198898 60730096740403458 139543068744681154)) (.seq (.w4 236654078960539138 128567636375834514 129552794429361602 198271601314828174) (.w4 50884094769172057 130395604432912442 135464812633069930 126315793625060302))) (.seq (.seq (.w4 125471312922087030 129834170568347278 36947527091553294 257483609404542562) (.w4 79871043760489390 130819753942779582 140108110409964102 169912830981250018)) (.seq (.w4 251149902750620482 189224669212089155 130256829816181554 251150323727276146) (.w4 245487638056737494 196117739565417726 131104192403539162 140111546385498794)))) (.seq (.seq (.seq (.w4 87613704880364514 231446718827268826 76072828086851282 137011383191144722) (.w4 72980365733468998 60730062415268138 130819753942779562 130256469045746246)) (.seq (.w4 138841777954953330 129412074180249406 36525340366411266 257483609404539930) (.w4 251150323617304054 43845041799797462 129693523313492390 90426535738281598))) (.seq (.seq (.w4 143342920868498922 125896402931489942 251150323730416298 79026591888677590) (.w4 61013006256377658 127722262218737334 140108123295387542 97708525155458018)) (.seq (.w4 139122849330954922 140672974747701098 60167494689952774 23998741890401990) (.seq (.w4 129274446247692354 128987899015401094 257483609491703426 140108011711041142) (.w4 77160061581597666 167411428042280778 61013006256375970 127722262218737334)))))) (.seq (.seq (.seq (.seq (.w4 140108123295387542 77796445812104162 213995201524339693 128423703341760558) (.w4 77760445286778946 58617896274823282 257483609487904378 65235667906006646)) (.seq (.w4 198232701691563602 24038302976905102 499017255817657 56084024420008666) (.w4 130682366705991702 130259767579839878 36803091692853362 129409132247322602))) (.seq (.seq (.w4 127585910034337678 61013178132371395 213999329037583754 245658018334968954) (.w4 138841777954952706 36525340452651230 129549985580123966 140112027433894934)) (.seq (.w4 198264948419271382 129412065524783537 83248777841675842 257483609448712534) (.seq (.w4 140108011711041142 191867879164681186 72693122664173470 98308122822772398) (.w4 128987899015401094 179553515363569550 140809882302089489 128426911820354302))))) (.seq (.seq (.seq (.w4 139543743060051678 128570917721933506 241724300749901398 40891492568172255) (.w4 251149902928353862 125327186524017407 128425228181639746 134338019416938930)) (.seq (.w4 143342920972570194 171066432153263254 220187775646240378 251150323730812410) (.w4 44972483586661078 43704975172768230 74242944384959158 77762481101277250))) (.seq (.seq (.w4 129696658676058226 56091540715539046 236655307202691374 129834170683166146) (.w4 36947527091553294 129549869724669442 130395071822365718 220187775763943402)) (.seq (.w4 241724300749901306 224548387234683315 43283531552456958 42996936973685178) (.seq (.w4 492600716756106 56085604972954798 45114016502841346 130680532753653054) (.w4 58624227094235758 236654169160093306 125896402931486214 33151175557713550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 257483609404542562 7818307443953550 73115334103109054 82685016074817046) (.w4 51863510515129086 128422960509683778 58202603095393834 134197286190648962)) (.seq (.w4 125896402931486214 128987898912112862 143342255144502298 251153424706903190) (.w4 159639294872716206 25684606853645450 775767734551106 236654074778819542))) (.seq (.seq (.w4 140108119085223542 149780657112554466 60168581354952862 127721493395736246) (.w4 251150323730288534 57038440341248726 134054044702415614 143348796376682214)) (.seq (.w4 2047549619149974 10345444640883966 126878773696331782 129694167579563014) (.w4 123926580508297830 125752787898797686 127580523945463402 198236550060904030)))) (.seq (.seq (.seq (.w4 129549869724667326 128988177975149590 140112027433894938 251153111138900694) (.w4 179512987899429595 130678741603258946 74380546481522302 125752787898797686)) (.seq (.w4 128987898829016682 129549869724664858 140112027433894934 123778859604319202) (.w4 139546277074731739 60448613173103782 236654078932880106 112382777959321174))) (.seq (.seq (.w4 241724300749901410 228770425876550639 29625694440063722 129693695190437466) (.w4 29667802511118222 61575015695714445 76071938984838830 4574872578103290)) (.seq (.w4 129694614257864266 130678741607320042 236654078895785598 220187775763943402) (.seq (.w4 65239202589511162 77025573164358626 60167155392254762 215963997412591906) (.w4 128704572714978770 130536745759475774 127580524131847814 241724300749901414)))))) (.seq (.seq (.seq (.seq (.w4 167271360452789067 60730861270011078 76071127236282038 140248805030037986) (.w4 257483158518960022 65239202589511274 53692169005538274 14848533043026806)) (.seq (.w4 127862643253642062 189224411515257674 14003429650667878 129414651064421954) (.w4 123784670685502558 130256400331116254 138841361343125618 65232940517625334))) (.seq (.seq (.w4 33151175407504978 257483609404542562 7818307443953550 7529518024529411) (.w4 121813774645791342 130253917844213618 251150323727276146 82689576206572246)) (.seq (.w4 98306980361476098 129130543416281826 241724300749901382 206538385779165806) (.seq (.w4 61011541672529790 127722262218737334 128567636465487494 74387139436023694) (.w4 225955375556630255 206537639429736934 93949336664084094 130395072036408926))))) (.seq (.seq (.seq (.w4 128426946070642902 159668052921227546 40884568984716830 492600537317494) (.w4 31174330805715862 134338028115269122 220187775641786950 7814931482611194)) (.seq (.w4 65232940517625334 36806806756724306 241720912130019306 128676746698890210) (.w4 89161182665704670 176136881652567530 74386065547794866 150384906292235906))) (.seq (.seq (.w4 56367045714707710 633342323917966 124770898056774138 257483609590664922) (.w4 131100812456300150 241724300749901410 13863980731374003 89161182575134334)) (.seq (.w4 257483609486985706 140108011711041142 138841778062826466 9641989160474115) (.seq (.w4 210898976740541866 212354079855034 56085587779321870 45113973785952278) (.w4 7048766 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1744,156548666096693690925333466342337137442826),(354,9107391240414082134856649470271534),(170,1471340156334476256995851119498272711024157480109874585607),(439,91388278803843334696037685365307719696),(1215,158977988539420776897683466),(1498,19185190360639672664110),(1275,1111747535422913247350352666670),(210,184309216751357637861106608567116032852771946463809598741268275208),(1467,1111728492959618865779939876979),(1745,7120961161047610572829),(1644,262729560139973718326599442572200986779655),(1408,7121276478995982163975),(53,866191961303914838980244096524788920075413557532588895931066816217092)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164454720825134721 126319117911002830 125896402931486146 231446748851539598) (.w4 198232589932632902 74380001000492650 129551424308448850 140112027433894934)) (.seq (.w4 61819172839693282 81703225280630966 61011537377560594 84090879164615390) (.w4 129834170675824706 36947527091553294 257483609404542562 124630710532902798))) (.seq (.seq (.w4 50882345492519750 43705808512419070 205128868619682486 61011541672529790) (.w4 133351761752950454 126319117908250330 257483609490001494 125896402931483022)) (.seq (.w4 251150323729629230 10625973677693654 43705808395371774 130395071974408886) (.w4 123927216273037894 1618908587429742 241724300749901378 29913423049300175)))) (.seq (.seq (.seq (.w4 128708390940901506 164459733114096230 123923213354470790 14009429682098034) (.w4 124628790577004590 7536273966042990 36947527246351966 30895716281290346)) (.seq (.w4 130252783874415430 36806806839564402 251150323849826282 58200725173541590) (.w4 7533375013457538 130260403249021870 251150323727276146 141899585180080854))) (.seq (.seq (.w4 126313478547643134 7572497775270882 3730778384568761 139513533496498758) (.w4 118859408336557918 80996265034189602 98026647845537454 31458631929765126)) (.seq (.w4 127723370353728858 128567636465487494 14007617206160878 128290095579333506) (.seq (.w4 129410987554834798 33145467368577842 7818427469202022 220187775578345090) (.w4 241724494026444282 139506979385184142 118859408336557918 80996265034189602)))))) (.seq (.seq (.seq (.seq (.w4 31034460926840278 97601695226333918 93943216462039702 7536931138111854) (.w4 58196362453126786 134338028005951106 129133867675356718 125475328644943430)) (.seq (.w4 31596225424327054 78243687634434 125896402931489606 241724300749898670) (.w4 210477171264815326 100279087754451002 60167748081748734 97604439710303926))) (.seq (.seq (.w4 51584268882872686 31036565520849378 33706875452853890 134338028011064818) (.w4 129133867675356718 17244343202418246 198230498384872322 11899273585691286)) (.seq (.w4 143344973943213686 129830571507915926 251150323640900774 210477171250535126) (.w4 100279087754451002 60167748081748734 261422876155905718 244957547792370030)))) (.seq (.seq (.seq (.w4 127723164183757014 128567636465487494 95350307767521138 143341495026912850) (.w4 258046147136265366 31458631884018946 134194206728455022 245657288101138154)) (.seq (.w4 125896402931482846 93984834689503118 212478514501521 196118435203584486) (.w4 51581623286693934 30892838706679418 57215692581176610 71655102940034))) (.seq (.seq (.w4 133775052176300870 126319117911527142 220187775763943402 241724300749901306) (.w4 33143917000461806 81699982525629731 129551067870070818 51583199391844142)) (.seq (.w4 128989711386480166 31318422754496022 258049359854633854 133489870659192410) (.seq (.w4 125471570540039898 128423969596313454 257483609424856354 140108011711041142) (.w4 65902565751725026 198235106816233374 73118144010853070 61012688413853586))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82545060269721278 140252129255426338 84092627132026438 46236184151657918) (.w4 140104403853576862 233098547299032034 241474428028392190 68191202290108689)) (.seq (.w4 227925318153866834 492957048702570 134338028002548430 7814931495194094) (.w4 73253865081734062 130260403249022594 84092627241998450 140105580674092642))) (.seq (.seq (.w4 129797230846221282 164455579996193538 128988178056943342 12456107506080078) (.w4 492600536797950 31455805782426502 134056411254163346 139122836327698150)) (.seq (.w4 7815180595957614 263391620473357230 143342920812003330 125896402931489942) (.w4 68229874320478094 134338023616613993 68370899468229334 60310272278993997)))) (.seq (.seq (.seq (.w4 128567636465487494 65978074506792846 95354667086318305 123780706399749970) (.w4 27655876416179670 354113671332742 57635937898004486 141941219632547426)) (.seq (.w4 68191124939676254 263395082139272398 58619399430538366 143348354002521830) (.w4 125896402931489942 7815180603428334 140105580674089902 211425128711134178))) (.seq (.seq (.w4 72454169759254 250723859179045662 128285938051783598 72837364807831882) (.w4 133491519953504106 236654078960537306 257483609490001494 139122849292553846)) (.seq (.w4 102106059273867126 124062331637139842 46236184142612546 68229874320478094) (.seq (.w4 130678475335602281 127443845255993626 159671012077274366 40885960555692814) (.w4 31736318657232902 123779576668554134 236654186340747154 220187775763943402)))))) (.seq (.seq (.seq (.seq (.w4 139263990419623418 85641877693858014 128425228082679418 241724300749899042) (.w4 130681524812547987 108863936945658138 40463722358706618 112381802882079038)) (.seq (.w4 129408621027066070 236654078960535442 143345055462789014 125896402931489942) (.w4 130395896543904686 140105580674091042 68226300898909154 241720572599803225))) (.seq (.seq (.w4 108548825050845070 147847731758433990 226098763033416258 44969516807031446) (.w4 27519051746051990 212353973028466 32300222093131798 74381843536741262)) (.seq (.w4 130396399039746642 127723370353723426 143345072653146694 125896402931489942) (.w4 7815180603428334 140105580674089902 187218280714017762 51584548063742806)))) (.seq (.seq (.seq (.w4 61013654775596914 98026660866492086 95351918311181018 141935842333103618) (.w4 12457039419087182 31736322952200198 236654078871536534 257483609490001494)) (.seq (.w4 139122849292553846 33143917008064366 33429102785793522 140105580674091042) (.w4 227473269717670882 187253150316825910 102108765241020286 236654078960537210))) (.seq (.seq (.w4 84798260306972566 140108088875616322 210302029122968546 65939771879919570) (.w4 130819393184532146 128567636375837254 251150323730549098 95352630274530006)) (.seq (.w4 84794575222019586 60449742762610270 31036419436122066 134337761629378286) (.seq (.w4 33710616463212774 128425193771697078 241724300749899042 57633575719180123) (.w4 27654931494542030 165021123988882198 220187775763943402 153718266))))))))
def a10 : List (Nat × Nat) := [(1587,4868134866367911343778118282461191),(235,869257954229444637),(53,18963770883309727891502),(1745,19037557851353665118215),(328,869257953960763409),(485,11437801044058183090198),(468,1341980201704754407786622861427),(520,869257954028118045),(1467,1418739993211789341),(1012,10993692461176691310067742401257516),(1172,104088207796570152509975293524725451241378014773357623573676687370)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139263745619202641 130678591239291102 140105189832983486 31036419601013730) (.w4 134337761629378286 165053984788250854 166144953768676509 141938015585109802)) (.seq (.w4 130395054780255318 242287018645327422 227925764710269286 31036419529576018) (.w4 33429141482051310 73257695978651878 138979281258745410 134338028003328222))) (.seq (.seq (.w4 126319117908250158 257483609490001494 140108011711041142 202697407273311202) (.w4 252414538860137522 139548046611256394 236654078960537306 241720624247148118)) (.seq (.w4 203689424468381582 60448613217799334 85641740315331306 141937676282694486) (.w4 58061710996605570 258464420986949226 127725040982753618 130397197944950358)))) (.seq (.seq (.seq (.w4 130535796540245634 7812333138019966 130260403249024518 251150323727276146) (.w4 119139881339820758 182755331852666558 130960491583047354 58198930843829166)) (.seq (.w4 127726724717676162 129130500519562886 45951028439748166 220187775763943402) (.w4 241724300749901306 156010884004479919 182755383318875962 60589342126313366))) (.seq (.seq (.w4 139543085924682770 223706144233950854 140108110409961006 177653650538830818) (.w4 137151721196555338 127723400419676498 60589342117662614 139543085924682770)) (.seq (.w4 129130569239039622 109888170873655182 171070194689707613 41310707119493910) (.seq (.w4 49328491816485202 44966948366386546 121812275561044330 133214859815489086) (.w4 129974925348245206 130252938505158878 37510494281341042 257483609490391982)))))) (.seq (.seq (.seq (.seq (.w4 139543068744288810 129130569239039622 182649452353359758 144328010194027901) (.w4 133913264251143718 241720624181612262 257483609604165518 144330333965683787)) (.seq (.w4 244109175745480234 58196353859390538 251150323835145858 185530573329731562) (.w4 129408131312846390 228914397593273478 130676533948910666 129133867672474694))) (.seq (.seq (.w4 12877718676246086 129552700084391542 143345068258296874 241724300749905046) (.w4 55381805972493383 244110880847627862 40743505026680410 45109743158363262)) (.seq (.w4 134056544441534070 126319272625639142 143342534430625678 214806191177931926) (.w4 236654078919902978 65094835843042902 99719887236566626 9363446590970850)))) (.seq (.seq (.seq (.w4 214839695314846938 171912583750553126 57217238683025522 40743505026679122) (.w4 134059443571459198 12878882608975590 125752787898797686 182609294395641482)) (.seq (.w4 37510494171369070 257483609490391982 171953403238354830 4437635372877189) (.w4 214872332728599762 127724998192992265 128567636375834514 241724300749901422))) (.seq (.seq (.w4 43281142604597798 121809354996256378 2043672261760214 60169625017456802) (.w4 183453830851135158 7814897079356918 37369765450286906 128425524409077250)) (.seq (.w4 12884702293989338 125896402931483930 143342143389634146 241724300749905046) (.seq (.w4 127439116635901923 143065573412114042 171912214468169282 220187775536137498) (.w4 236654083253669370 7814897176086718 128986919577390690 251150323849826282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179513643895331542 128284009611200858 130958219521622382 37510502874682438) (.w4 236651098251396134 220187775763943402 251150323730157050 128991506653715158)) (.seq (.w4 129974912549457526 241724300749897950 9641989206611039 186552761527895230) (.w4 131100820843070890 40885552609563066 70383815820438 55522650708836662))) (.seq (.seq (.w4 45113973725265942 92257411614574198 133352835520203334 126319117911002838) (.w4 130256327431360490 7814897123268722 124067472825454478 195278927019873374)) (.seq (.w4 133775052195956138 143342908092780038 195312299945303190 94931221974817329) (.w4 60730453349145139 139547995071648902 129133867675356718 128424931777384006)))) (.seq (.seq (.seq (.w4 251153424706902326 129408183001582143 126876316864551474 129974912549457526) (.w4 128426808733270238 251150323725441334 57352219840584406 35115560443124526)) (.seq (.w4 241720624181612038 257483609604165518 210895781336095535 70375239916058) (.w4 133775056509929006 257483609495244514 67067127785228863 98306980361471666))) (.seq (.seq (.w4 129692333652118242 129410936066606050 64671489431771950 13866561880525654) (.w4 236654078957263158 94931217734110806 92535137085363294 220187775645845110)) (.seq (.w4 130401140737379834 48245438633417430 235103715926809341 49047016887617114) (.seq (.w4 92261307152666630 134197286227742418 241720624181612038 257483609604165518) (.w4 122090653885564503 97887782997528154 82262906688178430 27096628812122406)))))) (.seq (.seq (.seq (.seq (.w4 38071481422122470 125893783004974690 140108136148438470 139263990527892450) (.w4 38387320352999790 139543365113416221 221874486546598434 236654079026203018)) (.seq (.w4 183454213146349142 251150323617304174 38316944153320150 143341967324677154) (.w4 129834583007501462 38393526789148558 184860544301077977 235950657894549178))) (.seq (.seq (.w4 245661205151156014 129690757343805442 127298615175614046 130819393349686426) (.w4 123923282069756486 92540497090776686 220187775645845110 241724300749901306)) (.seq (.w4 35012300906369002 184860544301077977 127723529349301946 128567636465487494) (.seq (.w4 64671146014609294 2040986896014306 196828578098119654 10772110978387522) (.w4 492600544264310 55522650753007618 48204331489100770 129974852339043842))))) (.seq (.seq (.seq (.w4 45111963623293150 125896402931486338 251150323835145850 35115563536453262) (.w4 353551021970586 134197281956889734 257483609424468550 140111546385761538)) (.seq (.w4 143488875585706978 60589342090923566 128570917721935742 241724300749901398) (.w4 222019712392010111 129410712769337186 72980271243265450 60587495235978798))) (.seq (.seq (.w4 130960487209698458 130394659615737178 130819393233555146 128567636362730054) (.w4 183451554562903490 130256533404191302 251150323727276146 45149407166143190)) (.seq (.w4 117728762372886489 153898292565575862 130819393239060818 140108093230619206) (.seq (.w4 135463962378181602 135886217734162387 91693619824235790 63549536777995974) (.w4 64952496285092626 127723400419674066 140108093230616466 65641442))))))))
def a11 : List (Nat × Nat) := [(55,106110590083101),(1651,633898144831564520468987740275),(1805,77380587377135658940317811),(780,9334975842036726448243),(786,76166569823758337760821279),(1526,316941969976517685754497998855),(1333,90060328641960060339180136308598005818),(1303,106113476223005),(657,106115556597789),(655,1715941834490773598),(320,1135013216687882269),(500,507613753788407334824695455816)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70477194474489809 72837364808878089 78328192659294058 74382659666773966) (.w4 140108088894359342 122341777505721314 122517805608929802 139543068744288998)) (.seq (.w4 1763137831376074 228911069072657830 126319117908248530 183454213146349142) (.w4 58197775383203438 125896402931486338 143348508730134414 50631688091671702))) (.seq (.seq (.w4 171072080010741305 131098514564252646 263390211642953594 133212020659651842) (.w4 257483609487904470 140108011711041142 128670626564742114 147989413994890962)) (.seq (.w4 44965690035210094 60594474648667838 236654078971546674 129974852334587478) (.w4 186547865201214722 130257766006063350 241720912007469170 123219740652142814)))) (.seq (.seq (.seq (.w4 183458980500539458 164424064636488022 60447578121113066 78743357201518186) (.w4 134338023820167118 45109189079927434 74380610981531506 223428010599714270)) (.seq (.w4 171066432136352950 183455102092119694 220187775642963662 241724300749901306) (.w4 193450543398296387 133350069484455054 126319272625639130 124911638789594082))) (.seq (.seq (.w4 133777801170983518 492845523471914 183455102092120830 42573109571292878) (.w4 125896402931486350 17705116000915342 78745869680186481 124907873339115470)) (.seq (.w4 127723340224207454 7814897176873610 92542275433861006 14010592617006338) (.seq (.w4 351966329245250 228914397694723206 125896402931489350 138844909102763918) (.w4 131912824153374794 244390650793886894 126315978289519430 44969478089808866)))))) (.seq (.seq (.seq (.seq (.w4 200769780745995470 130539387124387366 9925865015543006 133634306219378018) (.w4 7814897121434182 127579909817306566 44973485305693826 125896402931483854)) (.seq (.w4 64671146014609294 144436253158218722 91413257345504694 97745177163794098) (.w4 144326717482535414 128425228235639126 129696207668973054 53832628346617930))) (.seq (.seq (.w4 186548840043185558 5277919963710842 133352771138027534 140252129255427630) (.w4 130256469045743510 94931222026590322 140104408149464158 45109189184003042)) (.seq (.w4 151510003076465851 207238517999339358 130819393223854146 129130929926511174) (.w4 129550848836832838 199819713686736782 199780783891094037 224976153105469086)))) (.seq (.seq (.seq (.w4 103095082978182350 72974266861684870 4014014220142890 61293038086980738) (.w4 211117026510510 60589320597472962 139404740714628254 133209332077894138)) (.seq (.w4 126319117908250326 130256327311298134 7814897123268722 183458692911402894) (.w4 82367915477501186 112384801004129590 42717712742026850 3870287412134182))) (.seq (.seq (.w4 228910897192043730 124063877943726058 8233192473957470 71655267041894) (.w4 130259767582333766 126315978282571890 121816050849353422 92536275170299514)) (.seq (.w4 251150323617304174 27095927543536342 134338023708235266 139126671738870486) (.seq (.w4 98026638310215542 232013757576582658 71204116827650 128567636364041030) (.w4 94931277948980854 254105531811828830 45107664366931334 140104408149461574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1660887700806626 141514849725127681 85641753302337206 1622400430835778) (.w4 121816050795481038 140389542356913786 183454213143858774 251150323617304174)) (.seq (.w4 42609651222780630 247064963607495661 498274198029298 3870407638974470) (.w4 245661875098419202 98029147579810190 70300765757572790 133356524894490250))) (.seq (.seq (.w4 94931222024755782 44967004185758278 42577039515523434 130252783964591198) (.w4 251150323727276146 218358140024625878 10345290047096894 126874852202452066)) (.seq (.w4 245663842195406850 122797455117586490 124063877924327118 128283592997145158) (.w4 179795858789565646 220187775537186050 70446098687790586 129976669025668702)))) (.seq (.seq (.seq (.w4 241724300749897950 147002056835760527 129268957378450130 77902015961828962) (.w4 139968554061336022 119137301208570922 60730062380927234 210615500363073226)) (.seq (.w4 133634310509893846 126319117908250158 257483609490001494 130259531277471286) (.w4 140108088932636786 72799046278519778 78320839793773878 123923277733234638))) (.seq (.seq (.w4 129410270260038282 7814897176872122 130537737865203262 140105546362195326) (.w4 187221532004260834 135849440951338750 108722856054298370 61293038158022682)) (.seq (.w4 60589354956949182 179794720631757014 45110271330291294 7814897176873542) (.seq (.w4 140252129255427630 251150323729763926 101689016875719382 60589342108880430) (.w4 128570917721935742 241724300749901398 129556372197772071 167834155777984882)))))) (.seq (.seq (.seq (.seq (.w4 257483089772744586 60168293561994734 127726097769236138 128002611879545874) (.w4 139543068744289594 129130569239039622 100458759153848206 246645564460175549)) (.seq (.w4 129556372109856378 139967626333196742 253682387279480602 126315793600944342) (.w4 81138991239991274 60589342121332026 108721541614078714 130819753943303886))) (.seq (.seq (.w4 140108110409964102 150768100158675938 210054680776215382 139405325005295470) (.w4 77899460430859874 55526739509579222 228913796360638262 133634310439765786)) (.seq (.w4 60731698824023598 60026374974146234 128570917721935742 241724300749901398) (.seq (.w4 257483609424596442 129556372197771043 167834155777984882 140108024615997322) (.w4 81138991239994338 60168293542856382 246224188380907178 127726269474606714))))) (.seq (.seq (.seq (.w4 140108093230616070 125475328736566242 139543180416424311 129130569239039622) (.w4 229339114115239822 129552296297137955 153902892531391318 22308852683182450)) (.seq (.w4 58336743569948694 126315793575251586 7814901540786154 82544368779988462) (.w4 139543068744289266 129130569239039622 124067472825454478 129552296297138983))) (.seq (.seq (.w4 153902892531391318 126315793608020338 82544368779988462 139543068744289266) (.w4 129130569239039622 257483609491965562 241724300749901426 124204585136461687)) (.seq (.w4 81138943923656054 113193634478098458 127441775109409622 129555268499083494) (.seq (.w4 137293614054446090 232715886034227082 158685759522935990 22306894090276730) (.w4 55521207601791482 17846085389320214 0 0))))))))
def a12 : List (Nat × Nat) := [(500,7564034367764947001459),(1330,477901378829513368844379250704),(55,12952952861),(454,64305704672067641947670069115284774977),(1629,7564007338468252213313),(713,465521978436659568844099969053),(1501,5111694640612295721827738550616179),(126,50989009103770681265138378052903107719379898343004889996081299478014760445329975248007467649777431190485296353045280235710618356113666719773)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130676538244006393 100420031286544594 133211840430414186 127723353173331662) (.w4 130119665760669190 60731698823233758 60026374974146234 128570917721935742)) (.seq (.w4 241724300749901398 171214684829224390 143342229371690018 7814901322030230) (.w4 79488873388904334 131098179489698345 254386985424458498 193588330169437826))) (.seq (.seq (.w4 155306857302658954 130400809986493990 133356284295447170 257483609487904486) (.w4 140104408149593538 113789336904473570 60168293542856382 159633921865352874)) (.seq (.w4 163608569433234282 39618816300351494 134197264683176706 35962210111134278) (.w4 130112497566552042 241724300749897950 157135830403027715 107597707689922166)))) (.seq (.seq (.seq (.w4 130819753942779582 140108110409964102 79485282787466210 157135680103453009) (.w4 60730453266075182 236654078971545274 241720912010481222 139370094482491182)) (.seq (.w4 201610452831110294 133209405017758702 34273360250867414 130112239749235378) (.w4 241724300749897950 106330211310802531 181485120971772967 201613437959475478))) (.seq (.seq (.w4 203440018851171958 129410545172417202 140248804944448294 113789336756227566) (.w4 61012847322007230 236654078971545282 251150323730288198 156292954830641878)) (.seq (.w4 166568587872371994 117727271972441978 40466789016731650 228914397576367882) (.seq (.w4 126315793606184650 139543068744289170 129130569239039622 12744600472323074) (.w4 251150323617304178 254386997181782742 232857675765714470 130112909768203094)))))) (.seq (.seq (.seq (.seq (.w4 257483609500745950 158683100836200938 41310707119492974 241720714555624966) (.w4 245834425460002506 129411953802943309 130115714403472274 241724300749897950)) (.seq (.w4 225113599573331778 7814901355712230 143348508730134414 136871976122686614) (.w4 127443209639237886 233277109386942570 55943763883003490 125471566244941530))) (.seq (.seq (.w4 60731698800299322 7814901334607546 139969636489433066 139543051563895546) (.w4 189084666263965318 156010737898294866 140108110409174598 139404483031269866)) (.seq (.w4 133637909680161942 39167708493060822 125608270656772946 128005536859360862) (.w4 125474985042054874 7814901355712006 143348508730134414 52712942297652374)))) (.seq (.seq (.seq (.w4 187956227966566658 777983934006390 34558661995988538 156996656340998398) (.w4 127443209639235378 246222029231296098 125471566244941354 60589342109273402)) (.seq (.w4 203303159705437186 60026374974148490 126178380419895166 156010737899738366) (.w4 57213729767886406 12738158065684870 128986271009672818 131102873964841766))) (.seq (.seq (.w4 133212110838239098 42154947361574618 245798034191220934 241724300749901430) (.w4 40184369159379787 249320349715075262 130681864015643606 130398005502479970)) (.seq (.w4 158685759522937674 17241001639481210 126315978289778378 60589342121332206) (.seq (.w4 12744600472323074 127724031660985970 60026374974148490 128570917721935742) (.w4 128991678483730006 140108144744925990 220859806069627606 257483609424593878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251150323617304178 29488486535764694 92822723792539238 176277683615763954) (.w4 130681585013164954 71577829186010 60731862036454218 257483609403885242)) (.seq (.w4 156007744333742442 60168293616782894 236654078971545258 189084666163826246) (.w4 251150323703549522 45958243018971862 36106830249920138 163577505126223850))) (.seq (.seq (.w4 39625112722411150 246221281704088230 121390063114194558 134197277626536298) (.w4 130119665760669190 241724300749897950 52712942264749550 6550196762509570)) (.seq (.w4 231165561730960778 44547398780916102 57214782100276422 217655621759468694) (.w4 40180555073388562 55522650753007826 34558662142656534 75368852875185794)))) (.seq (.seq (.seq (.w4 244253783091253542 133634314798960326 119138138750914266 36101014803123186) (.w4 203295690863611882 60168293662526978 236654078971545258 153900599018720082)) (.seq (.w4 128991266278280974 7814901417839398 140108110409174598 107142184597920738) (.w4 136169290391820990 130260046728204058 107596874426946430 130819753942779582))) (.seq (.seq (.w4 143345055462791750 140104408149597334 100455211502083042 58339668435078785) (.w4 140111546484459142 241196728445115362 218639671898607177 60454480104459658)) (.seq (.w4 78322334329019474 243127827359403614 231166420717604442 46092629250609862) (.seq (.w4 92260761686708514 126315965404483194 130959980513398762 101967374832704070) (.w4 7814901333167734 46380379253313422 55520941356942786 65939144766034211)))))) (.seq (.seq (.seq (.seq (.w4 96057280850497994 169099869799121586 12741825995147158 139120976615244802) (.w4 78749846844280694 125475328740757090 140108024398155378 220362787076643810)) (.seq (.w4 96336646945441801 70303123618596934 246224189600239186 12596862091202850) (.w4 34558662142656534 125475328629083778 135326080944244522 130960375531903686))) (.seq (.seq (.w4 7814901521386278 220367099232587662 96336646945441801 70303123618596934) (.w4 64532414275980882 169135414958037986 217372106738963377 128567636364036906)) (.seq (.w4 160272191704862606 75451846563061 129838152236080306 130960478662495946) (.seq (.w4 257483609403890246 128704671592808810 9260866699595662 82402080841863833) (.w4 30332873802581686 128708416922258818 154462664157760890 160231466691005742))))) (.seq (.seq (.seq (.w4 36099554683325974 129551261222768070 140248761998187350 143345055462789014) (.w4 138980239110249622 136308412979678990 241156798126692714 100420194535018102)) (.seq (.w4 140104408149596742 136064690863938530 136026762006830141 140111546385373302) (.w4 246613988941700066 127441225357788158 251150323727669974 165968835542454250))) (.seq (.seq (.w4 80859319965781246 78322334371091994 130819393188334166 140108093230619206) (.w4 199116026114939606 144473798610981817 98729192871103550 96337304219486502)) (.seq (.w4 171211108174989662 130819393294503518 129130929926511174 135603634549624390) (.seq (.w4 175574167929294610 7814901417842806 199115738490933134 35962356028212317) (.w4 82408231383930586 205865605837686634 0 0))))))))
def a13 : List (Nat × Nat) := [(1216,34760196243505508356702237),(1116,68009087958331451931443315),(1432,425886134300885787311375368221),(1289,1143927628772199995590141272209),(1599,14020660466354859122717),(1654,1711436585595674653),(1247,517967287824105503),(713,842252854173261853),(1713,8302016688814283038727),(1096,518643502108573795000453418006512193503261),(1138,1332091492539758748345341927539),(65,3691774923651441888819939998162973),(1565,7859155228252898590749),(966,8892407067065226575902),(1414,76473450380638358002884637),(1462,4530954716275290331869298919936104152389041992377798412480962192344830566114581059844117153103893)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85078202051790673 2044737413383522 49476852880444838 28078355140646070) (.w4 775772033581366 130675812584593754 133351886342133274 139120976596110786)) (.seq (.w4 127022805350158198 14151975355877002 70302505257731326 125474194803592786) (.w4 251150323617304178 230006316743203542 82406461750578306 62982038320907958))) (.seq (.seq (.w4 201610405664065714 70304450786171734 228916248744758866 126315793607757582) (.w4 130119665746906710 125474847605588190 251149112489348514 171631237583247479)) (.seq (.w4 62986999132653302 128567636364036418 129552296283934114 199115738490933134) (.w4 74527486082748021 127724542977838538 128567636465487494 141234388214287778)))) (.seq (.seq (.seq (.w4 199077126532959362 78746561137806002 125475328740757090 7814901394509318) (.w4 251610821647470478 174447383220786525 129269270931639166 38917877754303130)) (.seq (.w4 143342925153507258 82124299578707894 125475328740757090 251150323727666802) (.w4 87755696482654934 127863167227071458 129273381215341038 213710294946748470))) (.seq (.seq (.w4 236654083258386718 122941705851309986 133774730161226702 173604105093320510) (.w4 144469821565245558 128567975615334070 112664300179885974 72692748941986794)) (.seq (.w4 72411669051148418 228915677471901766 78748700200339202 128988848048246710) (.seq (.w4 125475328740757090 140108024398155378 251149112489351894 103514495172774019) (.w4 13722822126375875 256779509777370698 65515858602823758 72692748898338946)))))) (.seq (.seq (.seq (.seq (.w4 246083473450928138 122936122584405602 129409166389877742 128988053503546906) (.w4 236654083250917082 78746999213721386 125475328740757090 140108024398155378)) (.seq (.w4 251150366653225686 34270319332858863 62139262643767427 129410665460863430) (.w4 144611963448920194 166566668116364734 40603145532019130 211125559952942))) (.seq (.seq (.w4 56930068587808346 112668036716101994 134197286221844398 122797399353265710) (.w4 100418167404433034 129553232509999222 130115637187648342 251150323727663326)) (.seq (.w4 123362104978152150 128710194920489222 82408231348670902 185986435607496554) (.w4 159670531186952790 133067447748986410 139120976654438090 58764625380052618)))) (.seq (.seq (.seq (.w4 12744420023537642 83392319943543634 125475328740757090 140108024398155378) (.w4 100418120164514786 81699956755431567 68331828109707090 4996183009596922)) (.seq (.w4 139120976606726466 58765123497824118 125474985034713278 36106843110706694) (.w4 130112196918841322 241724300749897950 159666743045292175 76632775737934978))) (.seq (.seq (.w4 12736895288017870 122800680702116866 126315724991564582 140104408149591686) (.w4 257483609595386850 171070289051811983 70383819758106 133210371374908530)) (.seq (.w4 126315978289647310 140104408149591686 257483609595386850 164595548701233919) (.seq (.w4 127722382455671750 251150323730155306 143770333541014230 127722313725578058) (.w4 122800835326840390 101720165278877482 155446568191461669 101689821288794434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70301315539078774 78750301993504338 257483089908534882 241720911897497202) (.w4 251149112489348590 150804489278298230 227364425449934002 78745199657421642)) (.seq (.w4 129133867675356638 102112424538607174 100139461482224610 113650124039065942) (.w4 85077823959272238 140389924686990894 241720912009956950 155346667236427562))) (.seq (.seq (.w4 130260076934925953 7814901540785670 99192121758650254 171211103879631165) (.w4 35960573824142082 125471622049369698 220332215395749458 140104408149592870)) (.seq (.w4 257483609595386850 21603893824623363 153614970807848406 159671067885900962) (.w4 171211005115303682 136025885729948670 143345055461477970 125467709360643222)))) (.seq (.seq (.seq (.w4 130960482914207530 102111771793492774 140111546498354810 158123852255960034) (.w4 228913409725893394 154325397061966366 777928110703734 58336743569955558)) (.seq (.w4 133212093856812674 130819582212116178 64532061983804934 236653151250616174) (.w4 124067773360704342 12744600472323074 125474194803592822 251150323617304178))) (.seq (.seq (.w4 241298410732362454 57780076975823558 112382838198566926 175573991859228198) (.w4 251572239927542786 133774811738607242 130119665760672326 241724300749897950)) (.seq (.w4 32019417169693479 7678261240598394 133634310495469930 35680808156335846) (.seq (.w4 129972069315842026 251150323617304178 46093255098866390 133211921953001410) (.w4 126315991175073486 46943810142673890 775827889913874 58761879645553558)))))) (.seq (.seq (.seq (.seq (.w4 134056527344241410 31736310184218342 129972159282218294 251150323617304178) (.w4 56689881211280086 6267257107977389 9640816575972706 127017380726375518)) (.seq (.w4 5419752695727690 633320891154738 133068250900136834 123926580609486566) (.w4 32729323818779638 140104408149593710 66604183019264994 211460101398662482))) (.seq (.seq (.w4 9820200125662930 143486127911538489 80997729581991762 140392866743782958) (.w4 251150323729763926 209210254789155542 191616472050241122 130114872564712438)) (.seq (.w4 241724300749897950 139793359220445162 67767761456140070 110836619821090695) (.seq (.w4 81139540830652658 60449824360826558 114492822328250406 30329824362827366) (.w4 9081517230460490 129130543363326010 128987881730543174 125045423875228010))))) (.seq (.seq (.seq (.w4 125333478746948698 143342220718965854 100420164374305942 251150323617304178) (.w4 113650732717939414 130395127753149814 94227607522316326 6266801934763362)) (.seq (.w4 9785183216534338 241720912010348334 143342929452014562 94230282331987094) (.w4 110833819487899238 128711247227061058 211460337615046474 100840637419293714))) (.seq (.seq (.w4 61152292024813262 62984284555511466 236654078960538358 128987881734868566) (.w4 251150323835145858 24278794227125738 9504992527326258 125049203449331770)) (.seq (.w4 39337861078257282 250725572855797898 56367135797216014 58900011164827954) (.seq (.w4 633342319984646 31596534694610506 134056540054815638 143342220779523814) (.w4 130115774417280150 32194089286303966 0 0))))))))
def a14 : List (Nat × Nat) := [(1414,39714540460277694327215232264816189486),(1264,1010234335991000394856519639176),(544,6490846480833415606285537284194333),(1215,284760363477640521218399641610),(1529,4827770616117025000337163995209758),(704,596759034265003887790055997469),(713,102814068924445),(90,102262299156509),(402,11622286499196070109213),(38,6862706751710446198810),(69,302201151486319497542525395120225562755102),(1033,10993531523833096002890026198335603),(228,18381284980506473501239872747123272339419737388911361951711239)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 158685772334433169 133631518798188234 5422170959318534 241723858275865018) (.w4 223146998357396262 66642664817102718 60448587447994034 130682568412694818)) (.seq (.w4 221035331511193178 57633210566508554 58898868789641218 84375240372456194) (.w4 171070370734742270 129130637857070130 12740679066914374 236651334506186190))) (.seq (.seq (.w4 139404483124990366 133212110917403810 32722447590297046 257483609463787118) (.w4 251150323617304178 67907935387622102 128708296493041362 27655842264975254)) (.seq (.w4 70379603166734 111113993014417014 164033522097523542 39340884690800106) (.w4 133212875350672474 126315973909221766 130113605534156718 143348508730134414)))) (.seq (.seq (.seq (.w4 43847515508808854 74104461754437246 215123704234576982 68335053658852986) (.w4 27375187608274462 39618829185253398 133775056513074270 64672846836338666)) (.seq (.w4 158683049406959186 241717909855080138 72839314710662870 217194330537397406) (.w4 154605274352125850 130818607199488966 64672799482518086 251153424706899538))) (.seq (.seq (.w4 107455295068243818 201753252009117767 130396399063470270 23017732732814778) (.w4 74524475113016922 35680894061320774 22033274703777394 126313169386540910)) (.seq (.w4 109286471615450838 124625058187119774 241720912010348334 20622372481506274) (.seq (.w4 40180555282843226 220887511647715578 130676538434067302 257483609403494094) (.w4 7814901422031778 139404482989854606 133637909680161954 40889113012670154)))))) (.seq (.seq (.seq (.seq (.w4 130364978278111814 125047854929741242 233135461453988958 32163354608209502) (.w4 129130727937478078 129972069315842026 12741018343378546 159667352717822758)) (.seq (.w4 131101211903591562 251149902742097786 17561067083992790 228490368307236873) (.w4 60448591700103038 236654078960535622 128567636375834514 241724300749901394))) (.seq (.seq (.w4 157281485604030535 241718670017238354 107355183707131790 28083839814010481) (.w4 226663138866171430 130396557929810730 135744359190305482 128567593420394210)) (.seq (.w4 106047671253012458 241724300749901394 135602406273747867 139544408844079562) (.w4 130819393165265770 128567636375706182 251150323730156486 240597115540970198)))) (.seq (.seq (.seq (.w4 168537087329372058 72834929610262542 129552047100594026 123780895314222130) (.w4 130679596247748054 56650766905576390 14144536460335974 157840943645003210)) (.seq (.w4 41733538067583390 134197273342313610 126319117908250346 35680735136517718) (.w4 129972069315842026 128987881622408818 241720911983739242 58761879618165730))) (.seq (.seq (.w4 130255781967632650 241720912010350570 126319753671151142 102111263706029026) (.w4 171068678517627918 73117383781193594 108863936959940434 82686287384610502)) (.seq (.w4 96480661637892390 126878661849976418 221029958517853786 134052876472615314) (.seq (.w4 128567636366921262 57773961008187182 126312284723023398 31317868730453462) (.w4 139261830059200234 233980319991792630 17521832362449822 129972069315842026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140104408149592870 14186524164430818 185569072155006473 14148105511180422) (.w4 12737277420045882 100420164377052066 236654182045650638 130119665760669190)) (.seq (.w4 241724300749897950 219341078741158695 134197286227352422 143342912271489606) (.w4 7814901333171350 246825747043389326 24988486996792145 46515494626329886))) (.seq (.seq (.w4 40462034474565634 159674473942160294 134197264752384362 126319117908250158) (.w4 123926288546336342 154885559513186430 58343297458570358 130675812592193514)) (.seq (.w4 100420117106462322 140108144770091974 139373092360887266 76061761801870) (.w4 232850228222696382 133215563986705498 227083792318926542 8799874834435650)))) (.seq (.seq (.seq (.w4 34558661926519094 257483609491965562 251150323617304178 51728080390822614) (.w4 133775060801488474 130396712732397062 241724300749901410 55527680319325631)) (.seq (.w4 39196152911822850 154885387865231970 58343297458570358 130675812592193514) (.w4 100420117106462322 165620216262365070 56228880763651237 36099498835776770))) (.seq (.seq (.w4 130676538234049122 143344986747506378 128423196616105110 241724300749900582) (.w4 30048379470119895 10064343314011310 5277980133623194 132646270333812758)) (.seq (.w4 225257039754625150 133067349062780118 133634319094058698 123926288544242246) (.seq (.w4 257483609405850614 127582534085578602 130114872563270342 241724300749897950) (.w4 148411257168369923 105207292036713234 127444670014098482 247774041271638934)))))) (.seq (.seq (.seq (.seq (.w4 133208284027094618 129130500418113230 129972236611948102 130112905469297654) (.w4 106053555251904734 251150323730157174 254351037514062550 140104408149593882)) (.seq (.w4 101437599371697122 3730778380243385 138841773640712194 24984686113266246) (.w4 35680928384749178 100420117338984426 251150323617304178 223563112036932310))) (.seq (.seq (.w4 9640825166037162 149956981618708118 53411094457810978 351845908939046) (.w4 41589188595089414 139407631291319450 24984114793093626 133212007814991482)) (.seq (.w4 129130500519562966 100420117310672454 129972236611947970 130112905469297654) (.w4 140112027433894110 160338395395726306 9504322437054638 234258921649935054)))) (.seq (.seq (.seq (.w4 1203765665143290 10345444537991282 41306459275067394 129133867592123550) (.w4 123922423075641654 127022960080916366 126178032636297511 70620173503938)) (.seq (.w4 131100034981763910 38213438586163066 35681018609077766 251150323617304178) (.w4 133356627992845014 125045844787239171 255093039308934566 101545969895278002))) (.seq (.seq (.w4 130399719096388690 128004669230747346 17247461292576246 100420117327970306) (.w4 10348459681320666 133634099962121134 128988053539851978 129552210345920702)) (.seq (.w4 35680919732552702 257483609377541746 218092230741902 353413550113922) (.seq (.w4 236656960913343622 24987489489623766 228912877079825962 128426812955367682) (.w4 35680919732554534 7814901334478434 251150323849826282 98015958))))))))
def a15 : List (Nat × Nat) := [(762,6021545606747632859068952158794163452390760563),(97,159587542759599086162657310),(713,9731727389),(367,18963829431755157782574),(245,16912375837),(720,8892344016669973397533),(747,517948595790659613)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99719818491531649 109849009187129294 77900190642277934 241724300749901422) (.w4 233554349524813775 214414025233467862 4012854516842506 139264355459989614)) (.seq (.w4 133495166446408102 34554835321428550 1763185127524746 140107234236504426) (.w4 91800879244188642 223704104068646606 85922382125141886 33992052781025446))) (.seq (.seq (.w4 125609391652537418 129975024134458286 125750034653185018 129133867675356718) (.w4 130119665760669254 140108106027434206 167797482278558690 140107010851150890)) (.seq (.w4 60731862034357218 61152309249902266 40044743924812375 24137525307834382) (.w4 130119665760669190 100420117310669022 241724300749901250 13687905177764822)))) (.seq (.seq (.seq (.w4 247346150854169070 130119665760669190 100420117310669022 241724300749901250) (.w4 256182806681945046 130537982611751730 111117673948842754 24562671125597306)) (.seq (.w4 257483609534825158 123926288433876594 38777127362298838 82545601499168818) (.w4 140108106056010914 93068092173785814 177822815237904598 34551291883097646))) (.seq (.seq (.w4 128423011847442014 100423183821248354 130819753942779582 140108110409964102) (.w4 154007424622861282 231024858600638822 130400943080545322 58900011159197910)) (.seq (.w4 13725871746256410 32722688002164090 247351528116391410 108725136566321818) (.seq (.w4 61293652338346746 60026405003396782 133071553896187578 126319117908250158) (.w4 257483609490001494 123926288433876594 129411331062959670 128429943890183246)))))) (.seq (.seq (.seq (.seq (.w4 241724300749900582 252132724368512867 186235493209149638 9926844139765938) (.w4 127017380726375634 49328908601591702 5277919963710230 133352831338610702)) (.seq (.w4 227087795237490182 105205208915316162 130960482914340258 78321449621330502) (.w4 7814901331463790 1760401988458338 140107234236504426 130218545663122402))) (.seq (.seq (.w4 24984883700894530 123923213260489806 100420117106462322 122800835430256526) (.w4 38815584597642890 99157057465155797 23436771219016826 130957416342684358)) (.seq (.w4 236657072435435362 100420117106462322 105208649385840526 161497030470834019) (.w4 51864829037711666 353061381799938 58902493839426694 159667928227578246)))) (.seq (.seq (.seq (.w4 34558275574894082 140104408149593006 257483609595386850 85922382097711495) (.w4 232713403518622426 34270577026076254 139404444445376902 70894916148390)) (.seq (.w4 210617501910631550 133634310500060078 143344986843451098 128423196616105110) (.w4 241724300749900582 99718576165323734 109851629161744142 12737797230366254))) (.seq (.seq (.w4 105208816819179126 126315836524924482 251150323617304178 112386646715112150) (.w4 247210756389143510 129129710144785326 140104408149593606 91236477591821282)) (.seq (.w4 85927007741740718 197951239594379946 3733368109866150 43563116914088926) (.seq (.w4 111397701343708806 77904219414528050 123926288546336486 143342233666657138) (.w4 105208662048709782 236654027395501634 129690641464495602 140104408149590982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 240697327993166818 254390374028087294 128567979973086766 247210756389143510) (.w4 129129710144785326 140104408149593606 159632551880367074 39765738541745282)) (.seq (.w4 58761854937400410 34555032907743942 227083148179604482 7814901394509378) (.w4 129130500519562690 143348508730134414 40607637072616598 39196604060991494))) (.seq (.seq (.w4 251149902928353862 7849957063856106 212435562729913 241723858274819062) (.w4 24988761959237254 211465315551190007 130255781799596966 131102959775583654)) (.seq (.w4 41306575368688118 40463271295254538 133634310593122746 126319117908250158) (.w4 69598611564597142 128987898910412366 237255885589254030 41306575389527929)))) (.seq (.seq (.seq (.w4 40463271295254538 126319272529694410 195981210014686178 129409965297960626) (.w4 45394293410564118 127018819567422386 236654078965780166 123923290659163734)) (.seq (.w4 130676087347809874 45430688866310870 56507589904374761 220888873221954298) (.w4 49752349295183258 211129906693394 161783646300602494 42152138465152654))) (.seq (.seq (.w4 133775060877381322 69595781181804038 35680919733997138 140107951496429790) (.w4 251850923195440098 257483609424989690 129374300937061062 131521976910551886)) (.seq (.w4 60594315590305470 233980332972507174 55525876383160454 44684154703774258) (.seq (.w4 128987899015922902 35818792566591082 58758663752319990 129133867675356718) (.w4 128853028365471302 251150323729632706 31177319220222678 128988160957682790)))))) (.seq (.seq (.seq (.seq (.w4 123082323180326554 70722814935105622 61010669720897530 60868970156459710) (.w4 1338271045977786 130963373427593086 134338028010933962 129130500420996654)) (.seq (.w4 159670462377823814 251150323729632038 135850875580783174 103095735865381614) (.w4 61011893842806810 139543068744419006 140252129255427630 123923290659163734))) (.seq (.seq (.w4 44726713765138318 98027644334836433 128712492663375070 127724830685599690) (.w4 220187775643881362 123923290608175730 130115744411092798 19816178326245262)) (.seq (.w4 99997230419481157 60448587546692446 69454554014091282 127439520180405494) (.seq (.w4 129834140543682018 129972026261445018 140248804954017510 31599416692772422) (.w4 4433254555780486 55668417717406322 143342920747384838 236653151277358230))))) (.seq (.seq (.seq (.w4 70620123961214 131523183780757610 128429677721879770 65235607691397170) (.w4 237217007440300702 241724300749901410 19776170654996891 141513028528575986)) (.seq (.w4 76493339776716310 78748352129992726 129130930016292486 65234697243397750) (.w4 125471441686694558 123923290659555258 48667363439087502 77903768286857777))) (.seq (.seq (.w4 139542583564764874 128992945446389094 128567636366921262 4433254551850498) (.w4 55668417717406322 131524119936565254 159674538315286146 220187775564843814)) (.seq (.w4 237217007540571714 140107951496433250 224796019033578466 8236207643493658) (.seq (.w4 161777856681148754 131523428572663438 123927216273034958 220187775564844658) (.w4 131558286518458966 0 0 0))))))))
def a16 : List (Nat × Nat) := [(1073,1605797944819014462862199116316136994781609991),(880,942109),(55,316947409072727256710657605649),(1789,11843327671405449052177),(322,31790169694894256271488590374695038951937731076103),(1685,52895817788409338661404704),(317,4138089460826075580291276625494131),(934,4056838482222434876682030077558816)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 241724300749901465 157841094161895067 11892569060085626 241720714445917898) (.w4 124063877937827334 254105244051341651 196264829282228306 220754788562046654)) (.seq (.w4 11892319916983666 242146281199046254 129130500519562962 43706847910495874) (.w4 251150323729632886 182189301340150486 72975705670489650 60730096740403498))) (.seq (.seq (.w4 127721119722833602 128567636375834514 241720912005631566 199955705245009726) (.w4 82406788168356337 63269281405274134 199921860733503658 93808272765159230)) (.seq (.w4 131522998969241182 128430197496680050 128567636465487494 140108123290537550) (.w4 263503003039505378 95633689653089818 123923290604113506 199115738490933134)))) (.seq (.seq (.seq (.w4 263535265666503469 128567636465487494 95633689649022770 69455868320616034) (.w4 140108106110668366 163435423298427874 66782161008529310 263393080864343734)) (.seq (.w4 78746591331418114 62841408239504854 134338028010671522 64813536970870318) (.w4 128849106995449442 220187775578738114 241724300749901306 238308286809182186))) (.seq (.seq (.w4 179235636106562982 130256327311560198 251150323727276146 214098393653648086) (.w4 56373402323323506 32300217798426626 138416808118911862 112662852773023574)) (.seq (.w4 183738041692786286 151790941152942442 82544695209429874 61013650486790138) (.seq (.w4 60589346496513726 130254334465085310 125892249665869938 130819393234210534) (.w4 129130929926511174 64817471163797062 128849106995449442 241724300749901250)))))) (.seq (.seq (.seq (.seq (.w4 228206578370515071 71578022777482 31316567329014658 35678806632501574) (.w4 60589320668122886 139546470447124078 123780740639819706 130819393234210534)) (.seq (.w4 129130929926511174 140107951496433222 143342925263870946 196542399082896534) (.w4 217234766537492178 204706969763778430 82406431698782046 66782014909122686))) (.seq (.seq (.w4 94366429550413494 140252129255426370 123219594627977110 128988156613691186) (.w4 251150323725438542 57351734605748950 143342220793157922 153586749646380182)) (.seq (.w4 72833555109318570 214277423839774398 239189389530959106 129130929926508078) (.w4 96338592617926214 140108136133365330 93243275291073506 122795376505458286)))) (.seq (.seq (.seq (.w4 128849106995447602 241724300749901250 131096972702811715 35681181905912934) (.w4 91551963306200686 56369622602811070 134197827389555378 126319117908250158)) (.seq (.w4 123923290659163734 155593151152981638 237216973098782322 241724300749901410) (.w4 142925634651326019 49470586554352890 122934266992068082 56225212861448210))) (.seq (.seq (.w4 228066648251762234 236654164857127602 140108140409720258 257483609595386850) (.w4 140669328345370138 60448789278429498 83388905395783506 233275326901325406)) (.seq (.w4 131103428028862062 17241306582159226 133216070759678186 134338015126032078) (.seq (.w4 73678053101211142 128990656279416398 40181173550911074 56369352195637270) (.w4 237217570082064006 143348508730134414 119001325682924694 155169117550479530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236654078919247634 128847419065044566 101971687050251714 248442889203420102) (.w4 78744031537073702 75164118353498 138557751767535214 129408861636989578)) (.seq (.w4 20340542158345718 130682366473208950 130113601278248514 133352835523350654) (.w4 129556715807247878 237220413463138190 66642475787653447 100000619109484246))) (.seq (.seq (.w4 127721188622928670 128567636465487494 105344301493978930 251150323725438542) (.w4 214699661147085526 108722855938428726 61293038286213414 61152296376796846)) (.seq (.w4 217373309408315050 208364963283799510 251994448014151170 123785581151718950) (.w4 138982270631085338 55662915947401066 57214782134883834 70375194297218)))) (.seq (.seq (.seq (.w4 24282312756888682 133493577241265154 134338028011327194 126319117908250158) (.w4 128567636375834514 123923290779226090 251148026027642766 87330391479127494)) (.seq (.w4 82545330887657758 66747261127953126 140812347627079350 122795376538357678) (.w4 82122177790152574 128567636465487494 92396448253675314 129973963272031822))) (.seq (.seq (.w4 251150323731205730 105062700871031510 89300635936558486 67486608611808306) (.w4 60168272078507418 60589320666941118 78745032193938566 236654078960535838)) (.seq (.w4 220191658294316630 128847990305130838 129552824521657794 241724300749901426) (.seq (.w4 60730745392892099 139546470358256770 129832740402038730 45954756577788966) (.w4 130255111770413834 130819393314164338 140389924686993990 257483609490001494)))))) (.seq (.seq (.seq (.seq (.w4 64813506890894926 251153424706899554 126319328403297051 177369967963610082) (.w4 100138161311780374 139545216350359406 60448587403299626 75089920467994470)) (.seq (.w4 63689260552358738 36100379211925826 155589079550723718 130819393330022194) (.w4 129130929913535046 128853028365471302 251150323730681282 76353035075033814))) (.seq (.seq (.w4 112662491955792150 139543601442654034 61293016649370302 155165118936319670) (.w4 130819393186760466 128567636375837254 64813395226336406 198936281733467746)) (.seq (.w4 241724300749901430 81841179588333883 112662771239029010 123923290779224862) (.seq (.w4 241724300749901410 106893728212486343 104644432336721854 151506957853985730) (.w4 82826964787464390 108299397908204822 67063257946851014 62845758981080950))))) (.seq (.seq (.seq (.w4 140252129255427630 257483158518960022 129550835978931790 130258616526375762) (.w4 96799584456609678 126596529875390077 198934233056349702 241724300749901430)) (.seq (.w4 155976186106417130 127724426934554382 130255657292074574 60731509783725742) (.w4 236654078971545274 251150323730288198 211888123970427606 250448375847915138))) (.seq (.seq (.w4 126598527002024734 107595362657177178 176979245098403694 130819393239058106) (.w4 128567636362730054 101966288261287502 140108144835233414 257483609595386850)) (.seq (.w4 124624890764105043 239751149792072058 218435623784066 235105803314462722) (.seq (.w4 126879151684522102 236654078966173394 143345055462788614 122796570408590486) (.w4 140107951496431354 4011 0 0))))))))
def a17 : List (Nat × Nat) := [(84,18963770873409760911374),(1568,554655475207271122303122145311),(1420,14278649203998154023027),(1414,58337054086007425858428974),(934,58336943342489288671871006),(346,8356880180823561750882524846760044),(1055,58336020870163317031026718),(1078,76470941357708863730991134),(1621,21269980570613415079885320293890375690),(1091,344396995731708538548445549126131059736606),(1405,68008534492958846465745011),(1544,2821368253816473070534653869836973660918857736),(583,453137439408033062227729137710),(560,4868231437479773538396530901729326),(1222,43827804221109206132195359),(1291,4243260097041766023199),(1685,517976083581485088),(1102,428375616455350372748633817134),(687,3570100278813185372925488683008046),(899,537312222705715395363961536553),(1364,1951533011010685635986249099577687115131363359),(1002,12505366069764368287116558440562779108118622185253850382180383)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141131893186042849 66223793710763221 116462408426526354 71708771888991270) (.w4 232289086455878090 107737839484470966 211883563778116986 236654078960536498)) (.seq (.w4 64813373751234134 128847088413510482 241724300749901250 240316581262102066) (.w4 71354662722206 249323420839641110 256779853406342786 96759581017705998))) (.seq (.seq (.w4 155167030313029258 124060450332151370 127582315032812102 129550836084444618) (.w4 130258616463855098 143348508730134414 46098701116349590 133493577310602534)) (.seq (.w4 257483609487904474 140108144770091974 197772772001913826 129271332485531574) (.w4 130819393132102322 128849094162192966 241724300749901250 46374752816628415)))) (.seq (.seq (.seq (.w4 140108144835235266 172721834082114530 122795376493399982 129975865891948734) (.w4 24701179522647030 58758255843281862 236654078962898454 257483609490001494)) (.seq (.w4 237216827046956622 140108123235487150 135847216277428950 62845406874372890) (.w4 62279476200803746 72833494979118770 129832405394331290 35678046487121518))) (.seq (.seq (.w4 128990441536815514 140252129255427630 257483609490001494 140108123290537550) (.w4 237216827156667362 118995385913803082 69881538249951970 129973477908351554)) (.seq (.w4 36947561510407786 203577191382582310 129133867675356662 127582315032809030) (.seq (.w4 241724300749901410 11612631864118730 139512249315954666 98025505384110702) (.w4 123781526636925838 31318933881685910 31737577107688050 211121265253694)))))) (.seq (.seq (.seq (.seq (.w4 57493027130900482 148274118845074926 11751981978295070 133634319093924226) (.w4 127723370353725146 140248762099633798 123923290659163734 124208210313809806)) (.seq (.w4 11794622425925250 24283455298012257 126175107611035346 183315451364576858) (.w4 71577815162174 236655590790995110 143342920804142538 14429520424148118))) (.seq (.seq (.w4 203577135674101362 140111408835923554 60730453390990306 98870450013406906) (.w4 180040539789657774 157838826273443350 41730436996993438 31736318657232902)) (.seq (.w4 129972026156188566 72974494508976058 133634310436357822 126315995470171874) (.w4 58620954324045390 128708369678274538 11756113736827290 237213391078364826)))) (.seq (.seq (.seq (.w4 69074299250610062 105065004159798885 50033798705776094 50883510683369474) (.w4 129412087061086898 43281229589319766 225676709581884186 62279476167775810)) (.seq (.w4 73114969945868278 130819393233553430 128567636375706182 58619141847191082) (.w4 122797386577416170 123923290604111610 241724300749901394 52850828996023915))) (.seq (.seq (.w4 47921855714237326 151787114250833502 263391968416829882 40463554812511758) (.w4 27654918609634406 180359053498326182 69458196208227946 128706539912367754)) (.seq (.w4 128990441536815514 11612631832789326 134056535854221106 129133867675356902) (.seq (.w4 128853028365471302 140108123293945282 237216827156667362 194147771181728075) (.w4 231165312619450638 65094878912780422 128849137078175494 241724300749901250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58759690429568399 168112774605641102 63267859835849298 189929189975066794) (.w4 17382838749695490 40463722296312046 70375186956394 68335925444674322)) (.seq (.w4 134197277637414506 128853028365471466 237216990259121602 251150323620843074) (.w4 139263990417136342 130223721093992074 241718429453719666 257483609604165518))) (.seq (.seq (.w4 246503349388215943 164596441972675862 137010996587206222 102250056761678186) (.w4 104078497387059470 60167138232437610 72833868642584246 13444366643431306)) (.seq (.w4 130115783065404634 126315888089962610 257483158518960018 124204726976843342) (.w4 140108089026612810 236654083250920150 45354445784024890 45675218552559750)))) (.seq (.seq (.seq (.w4 212396922045570 14566736040499290 133775052357305986 143344986748030690) (.w4 128430197346344086 236654083250913610 241720912010872634 220187774644493282)) (.seq (.w4 140111546276577658 69460308141251554 13444366590873166 140111408835923522) (.w4 238310112155605986 44685705185266290 182188825592928618 130115783162924638))) (.seq (.seq (.w4 140248761998186610 72976306985307726 61012847322007230 236654078971545282) (.w4 251150323730288198 105347508707498710 220894125967350670 55663023167573610)) (.seq (.w4 211108547598698 219340790892270502 72973751377923702 139543068744289266) (.seq (.w4 133352835527153442 130819393234079458 128567636362730054 123923290779226090) (.w4 226802390347875974 128423368413742910 140108123396047178 203970165005687510)))))) (.seq (.seq (.seq (.seq (.w4 129975032671438778 60588577544537790 236654078971544822 257483609490001494) (.w4 140108106110668366 129378338390875106 135889430296465458 102811911531469070)) (.seq (.w4 60448587403953898 67908060844722206 14570292273419270 236654078960534522) (.w4 128567636375703046 65233619241340906 128709834087009698 123923290655103278))) (.seq (.seq (.w4 140108088827907666 53942095444646882 189926857594831994 129412009658353062) (.w4 99997230511362630 127723542153989942 127582456766992274 130958223751579270)) (.seq (.w4 123923290604116550 241724300749901394 50880550376282474 228915656053032298) (.w4 104078497437649754 61011889580084074 72693144027334318 128567636364036118)))) (.seq (.seq (.seq (.w4 128847290270027306 130253879180332482 241724300749901378 197668355936127839) (.w4 60449085640083730 129973473616402378 182188640915096590 130114932741179402)) (.seq (.w4 176979511309047922 128987898989055478 128429879583900030 127726509965508938) (.w4 140389924789751430 257483609490001494 140108123290537550 19323460743011298))) (.seq (.seq (.w4 133772058788299178 140108118997142978 178913609259883490 232994839734589742) (.w4 129830923739796486 35255855392818090 35537862936298974 5137380050141750)) (.seq (.w4 4151762349654030 189933295897477246 129408865766932534 228911369575142766) (.seq (.w4 182188997466462154 128426082753644554 127723344583003846 143345055473143302) (.w4 125610001624800406 129550848863967830 215721044010405366 0))))))))
def a18 : List (Nat × Nat) := [(329,18963829431754084040734),(417,8657985649),(95,63224133443601),(317,52896371321349686392922176),(727,564905951387615350609752206099087813910558),(1685,63229502390318),(1532,415045667728417164443238817232671021749340527472912400507352754492530764256698372)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 130960478554494961 73823532240017990 140107951496433266 97713584626932706) (.w4 238060160996281058 33006903248359014 78746591171118010 199077191003868766)) (.seq (.w4 127723241448478706 257483609490001810 124067335269584482 123923290604113398) (.w4 215722762116861838 88737698919288437 63408782006360798 91275560551384826))) (.seq (.seq (.w4 33851323841841694 128849094159568430 237216869935943106 140108123296172222) (.w4 193134404890729442 150666784932825346 130680382306717818 91130145908392906)) (.seq (.w4 129410051353283090 129975032676817630 69460532573963258 129130929926508078) (.w4 128853028365471302 65239065137057218 251153424706899554 34132797865692662)))) (.seq (.seq (.seq (.w4 223708506367265162 125612106206218406 139543068744288810 129130569239039622) (.w4 140107951496431546 90817134164909026 130678715958626698 205410313509077954)) (.seq (.w4 35821657309644730 257483609489212406 125752779219209806 139543068744288810) (.w4 129130569239039622 35860251998752654 33006903209037413 129413727743575054))) (.seq (.seq (.w4 73822913813091214 103091303410631926 98166590774511642 60589346366883526) (.w4 127723108436610942 128567636465487494 123923290779226090 129550848969346546)) (.seq (.w4 215723049870888846 122375461764274117 112663118976190738 183738432578063982) (.seq (.w4 182187245082971742 44686405352232498 257483132833959538 58761794891615822) (.w4 129550848969346546 122514502678547174 60589342083319770 139543077334485874)))))) (.seq (.seq (.seq (.seq (.w4 129130569239039622 60911524926001038 196542550416886181 144891737567725794) (.w4 170511208925956270 140390405777854246 71848478638149198 60589342126311722)) (.seq (.w4 61293519184660906 172479996180498122 98871983373094530 130819753942255278) (.w4 140108110409964102 174413355412036578 165439630053149122 73963904706088338))) (.seq (.seq (.w4 72132152650698570 105064806568757258 144893386822716366 123923290779226002) (.w4 124063929298259498 122515619370043198 87047985587750938 60448827973241730)) (.seq (.w4 32443948995511986 32866191568737938 237214894226607710 60168293605379682) (.w4 236654078971545258 251150323730288198 24982095070730966 178813608357072330)))) (.seq (.seq (.seq (.w4 69738670560709546 128567975767903878 251150323725438542 250059174338304726) (.w4 80011575152938949 136450198549629350 39625233126724742 258048728282238442)) (.seq (.w4 115900265981612122 129412108580492946 32440985381441126 128849454938131950) (.w4 65239065137057218 82544729702076002 60589342083321146 60026374974146986))) (.seq (.seq (.w4 61293519163952146 60307858512086730 128570917721935742 241724300749901398) (.w4 106053433893553858 72063354080886 223706199969832102 229337185632328042)) (.seq (.w4 58761683227053614 91551928956820054 60589342083320818 139543051563895682) (.seq (.w4 129130569239039622 115901288152630978 241724300749901410 153899649873775491) (.w4 130680154772673670 96337974143157202 60872500740294586 60589342100622650))))))) (.seq (.seq (.seq (.seq (.seq (.w4 236654078960537470 123923290659163734 241724300749901410 153581643035774450) (.w4 46099355082884858 57636874174795286 351957575206190 68335925444804610)) (.seq (.w4 129974010626641514 134056527264023454 257483609487904486 124067335269582470) (.w4 185428223066179390 140107951496431542 138982515551181794 236651944364806006))) (.seq (.seq (.w4 126874848118736175 24423033095913578 63406157757094250 125469874046045850) (.w4 257483609494851282 124067335269582470 236654083337422654 220187775580833718)) (.seq (.w4 95634905176148018 140108123218579058 238026966436617186 163468815465645750) (.w4 212860779564566 153618934957939118 220187771297925790 127723366058624302)))) (.seq (.seq (.seq (.w4 257483609490001810 124067335269582470 122800040748058430 123923290596116406) (.w4 46697038602112910 102393697639532553 78750662888587266 129975045557127838)) (.seq (.w4 34411340457643634 133775056501673602 237214830011551722 215684154482691526) (.w4 123923290596116406 46697038602112910 81137067068167537 166848439332046526))) (.seq (.seq (.w4 129130925619878546 63263882689449542 140107951496433246 81242621269973986) (.w4 230037338272237262 62420127769497618 127723099868563986 122795449427103318)) (.seq (.w4 63265454605797302 140107951496433246 235073811348397026 102386524993424918) (.seq (.w4 130254798368611646 129972073576074866 143345214380644746 237216869935946902) (.w4 215684154482691526 123923290596116406 251150323653480030 129941962548255446)))))) (.seq (.seq (.seq (.seq (.w4 95634063363736486 251150323730683418 243235640776006358 31736559190873982) (.w4 130113893216747526 123923428067445430 140108136175570530 243232509749042146)) (.seq (.w4 31736559190873982 140108136175439566 215793179170642914 211224548416582) (.w4 134056527163235074 257483609487904486 122800040682130986 236654083265991830))) (.seq (.seq (.w4 199077165297110594 123923290596116406 140107955714854494 161608408635218914) (.w4 72411282579065126 73819353210887246 96482134804991602 139122754799077182)) (.seq (.w4 78046159402504054 130679390119071330 128847028227347994 140105593559911874) (.w4 199112147889495010 46660552710756745 251150323730679490 60911387370134230)))) (.seq (.seq (.seq (.w4 239469249590792597 90707207582713518 135744359315738642 127723219963021062) (.w4 125471394441662358 69878566063246754 251150323725438542 13447165778565846)) (.seq (.w4 82127044052848194 128993147362024158 241724300749899458 128429591822899935) (.w4 231161734825053734 130254304484464150 126876248059478034 26958682961543962))) (.seq (.seq (.w4 62424461402768422 126315995470040782 125610001745776618 125469328562264662) (.w4 129551261237972386 140107951496431554 138982515551181794 242040517708550006)) (.seq (.w4 217373000019283585 13444319350427962 57639292403781066 27940366431092754) (.seq (.w4 130115679940313874 94789629949970326 138982519846407670 130958636013916018) (.w4 236654156265362582 128853028365471238 237216990195027394 225414738))))))))
def a19 : List (Nat × Nat) := [(254,52896371294315440889126973),(1634,470474041341764824364778635308),(1728,1282562099993309950069040201738),(432,87418892853294),(443,57430913249735947504738348),(1719,34397831335892760936790626375326711854)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251150323666721501 221563377430239958 130537939634028926 137996811846620082) (.w4 176277318550228794 34414303878125782 123923290670173742 60731303680347634)) (.seq (.w4 61152309249902266 130256417474154098 126315724989728026 203296511202365418) (.w4 71603695980034 125751877281586342 139543051563895546 129130569239039622))) (.seq (.seq (.w4 27978952650854286 125330652561343573 75791348775588786 130675799588278702) (.w4 139967596266985694 83111287354756226 125612106175286874 60731303680346370)) (.seq (.w4 130114236869576378 45954765058411142 143344986739907358 126177362427714710) (.w4 258042187084665274 98871923212357226 130819753942255278 129412061294959174)))) (.seq (.seq (.seq (.w4 60872900276585242 140105962927233622 128390203855018978 79590839986099594) (.w4 159670531003321950 129838207830393982 123923290656541354 128993147365688966)) (.seq (.w4 130822880752502466 140108110409964102 128390706366192610 128848960910464394) (.w4 241724300749901250 221880525335598475 26529130492395522 24982096039316970))) (.seq (.seq (.w4 243409461290408266 257483609487907834 125610001624796610 60026374998923862) (.w4 107595774872062210 61294494097409726 194009005051676362 128993297690726270)) (.seq (.w4 128424287637014210 129552755856841066 140108110409964254 130077954203655138) (.seq (.w4 237216870086285442 251150323666718290 161359491522468566 129691878501191242) (.w4 122938020771469206 24982233596757078 125890785162238966 257483609489869482)))))) (.seq (.seq (.seq (.seq (.w4 125610001621388878 71848319664986710 194009005018646206 242002369806012682) (.w4 129130569239039622 140108123231817298 130218691692010466 172054124479976494)) (.seq (.w4 194007957050558226 123923290658377994 66922533406445154 242002369743488702) (.w4 129130569239039622 153516792263806862 105348837048652069 126877957526065630))) (.seq (.seq (.w4 34417769939930754 127724521313604654 128853028365471238 125612161929252290) (.w4 125469328562264662 60731861971044014 130822880752502458 129412061294959174)) (.seq (.w4 241724300749902090 121386962148823835 223709008926936682 130678715867008050) (.w4 34411348963825818 125890785162238966 127724521399585450 129550651419725802)))) (.seq (.seq (.seq (.w4 60872900272131570 242002369742964398 129130569239039622 251150323752963678) (.w4 176278416978189014 126877957554247894 34417769939930754 126315793515348354)) (.seq (.w4 123923290779226090 60026374998920690 139543068744289594 129130569239039622) (.w4 140104579946712522 129798261638372322 244253838823068722 201468280866406774))) (.seq (.seq (.w4 257483609487904370 125612161929252394 60731222081870422 130822880752502458) (.w4 124204774225812038 128991158687698498 241724300749899458 101969221729818207)) (.seq (.w4 13444349483221378 139545903486669594 236654078960540382 129550651299663446) (.seq (.w4 140106027351218774 129380322665765858 36944584990855482 128426748672675818) (.w4 251150323730153854 238061719082343126 176135958177711794 169661947840761278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 158686335055890326 41729045427720058 633329448721726 57915235247390734) (.w4 148274118845073002 130115783019528566 13444349438531698 133634319093927370)) (.seq (.w4 236654078960537306 128567636375703046 129550651295338062 129972198145986034) (.w4 128993765853829854 241724300749899458 128847462098833675 251150323731336642))) (.seq (.seq (.w4 30192135250483926 173886666639216254 105345933606850094 251150323725438542) (.w4 60589342115568342 83107799785704435 188940995212937330 203299796712754762)) (.seq (.w4 77479004753824154 61152274845992662 127723529303164586 128567636465487494) (.w4 241724300749901414 180218280673512938 159529888217367382 72114863672870)))) (.seq (.seq (.seq (.w4 82405078775300202 236229959467342186 63265746720592658 65096966266751146) (.w4 127724534337572490 125612161994264466 32866191506211738 24988499948146254)) (.seq (.w4 242146242619710454 32584677921197634 243553462887585302 36948274575511126) (.w4 140108106220637806 257483609426959062 172516640838321798 61715757494241429))) (.seq (.seq (.w4 140108114805591686 158789441210227682 60450378549890126 83107799826761886) (.w4 129834278056822898 128709357308937054 248898072985405518 155167000303960774)) (.seq (.w4 129412108540644274 125890677649376154 153481663613703702 128993293394969626) (.seq (.w4 129556097315440322 128567636362726958 123923290779226090 58765278228582286) (.w4 493253508242007 184016029327363958 35959147895524946 236653963062741046)))))) (.seq (.seq (.seq (.seq (.w4 128849094162189830 241724300749901250 143348371105318534 138986100735319190) (.w4 184016514440433514 35959147801942878 123923290657068078 143348371105318534)) (.seq (.w4 198936414898166934 181805027423227790 74944892450704977 198937986861697074) (.w4 140107951496433098 65765663669165026 60448789272399782 129409995355264242))) (.seq (.seq (.w4 125045969242099290 159669551861403138 128705668149346930 13158957309169218) (.w4 235106224221520254 45956405749947142 133775056493156882 128567636362730054)) (.seq (.w4 51582082746486350 198940297566427734 140110889255374450 97714430735490018) (.w4 129269227825728226 125045969353509526 247490676482049942 22032342807675666)))) (.seq (.seq (.seq (.w4 492587651760138 125469225416197734 139123248641544054 184021793086970718) (.w4 51582082746486278 198940297566427734 64675595496918642 251150323836718674)) (.seq (.w4 118999302750051030 191193821469018850 23292752375385694 198936221628960226) (.w4 129978498762215026 16819265998226454 140111409064906730 191162765793762274))) (.seq (.seq (.w4 36807827930188150 129971072658899594 93804355880160862 143344986747112050) (.w4 58761683227057302 220187775645325910 22912403070062478 55669560278850169)) (.seq (.w4 132511833611632646 236938848271404738 130256516286449286 69600758988216434) (.seq (.w4 22870355140611694 128993765853829718 140107951496436486 263362256961215458) (.w4 70439115199289018 251289373235549386 36806819827879518 16857074490086934))))))))
def a20 : List (Nat × Nat) := [(1685,7718445102),(1729,63229502423071),(605,9086997404117525935137269501534272),(162,103911567269952),(119,674078071715410929182526224030032443106192175981396643756295030571055)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 129133867675353565 58761683227053638 257483609591186874 128992627675303538) (.w4 241724300749904646 121530803718947466 185421673357054674 3171036842888606)) (.seq (.w4 263394665609363542 228909561320637926 129415789272432642 143342706050141738) (.w4 243409422569249942 129133867772084874 128424291932504738 140110889255371230))) (.seq (.seq (.w4 22908855418297314 3168236359188601 50876660195201078 257483609583458938) (.w4 234683732584500778 237213760445160006 130253058841052378 241724300749903986)) (.seq (.w4 18089222430622346 147001936530968442 40743505026679958 126315973994415230) (.w4 143342706050141738 129133867772091542 128424291932504738 140110889255371230)))) (.seq (.seq (.seq (.w4 238305087043869666 126172710943005306 236650784642372026 128429677721882118) (.w4 241724300749898206 246503349404861067 22873808294320646 16822049234682530)) (.seq (.w4 129130500519566086 124911897755586446 257483609591186874 493253589900039) (.w4 229478090486910830 243406583496645462 58765140672054714 140108110407866950))) (.seq (.seq (.w4 257483609595386850 130682121883911815 231165656152477302 775333992796026) (.w4 133208709206442002 257483609487904470 140111546318786170 94368472970402786)) (.seq (.w4 128284001020352974 130963373469145162 129978597556030934 241301581578699354) (.seq (.w4 128849111339440710 241718429520563650 35962240292163470 130224519977308138) (.w4 58337486488804414 58761880915349482 58941487748422358 221735527216650181)))))) (.seq (.seq (.seq (.seq (.w4 98871403549365906 60167146878864698 60026404984522430 139548046554891962) (.w4 127723366055744042 140389499587989126 257483609490001494 93242492362886778)) (.seq (.w4 251150323725438542 176277974666812118 98872228163427026 60171811175598994) (.w4 60589320644396734 127723529350879694 128567636465487494 93242492362886778))) (.seq (.seq (.w4 251150323725438542 53692199109106390 96197189353282686 105064110800441442) (.w4 93242440861682638 58761880912465526 140107951496431546 138841778062826466)) (.seq (.w4 128002543333478262 62846592326342095 128567636364036142 140107951496431546) (.w4 197427176220072662 214416920215097529 91551572330481342 133773750873164334)))) (.seq (.seq (.seq (.w4 129130929926508078 93240379305692742 129693562037145166 90747872457330574) (.w4 117026015552016569 129692217681447454 39057588745470706 7811778897053590)) (.seq (.w4 128430790010667022 129130929926508078 69597533524790854 123923290702941778) (.w4 247491123272290162 241724300749901422 86485817346132499 61297401902074410))) (.seq (.seq (.w4 103235498336388798 72835118590266222 156152390282708698 239328254427334326) (.w4 102106965688522698 64956344587323438 138842173090762294 175573953125620602)) (.seq (.w4 134336778287910518 140252129255427630 123923290659163734 143342229308771962) (.seq (.w4 234542913491901590 241724300749901422 140246837913754491 140108118995570254) (.w4 71848964079164386 73965266160751987 156014298509413834 129130543315752306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128847294505356870 140108118997667266 70832037156297698 63265665113332370) (.w4 102953731318548278 129414015441897146 40463722415462526 140252129255427630)) (.seq (.w4 128847294570368598 241724300749901250 60448974084150643 124201273907285578) (.w4 129837739896279690 163615205078797966 133776877524419050 140248761998184166))) (.seq (.seq (.w4 58906372020047430 143342229472480806 128847294566177942 241724300749901250) (.w4 135889357348443507 71707590806278014 72833868630787758 128708395398268810)) (.seq (.w4 129411910857589538 92962207074160230 69600582951307850 236654078960537030) (.w4 128567636375703046 251150323725438542 58906372082571990 143342229472480806)))) (.seq (.seq (.seq (.w4 241016394625948822 130536629743717770 29203928748985946 166986234792706430) (.w4 140248804945889866 125893465172545094 58761880770381450 92718484953701078)) (.seq (.w4 150804717810422101 129269992304219782 113650596472357722 60448789275020270) (.w4 125333272587734602 39480655804825970 128567975666455178 58902480840363598))) (.seq (.seq (.w4 58761880796859214 13061066544585430 212027573945045329 60448694800549738) (.w4 124201243842514498 128567636375703086 58761880790961742 241724300749901430)) (.seq (.w4 166846734214928339 229193192448529202 136307631225505454 60589320667598606) (.seq (.w4 125330991985792134 129696143233457174 13019267824160350 140392866743782958) (.w4 123923290659163734 58761880770383354 126319349832813130 58906372128837238)))))) (.seq (.seq (.seq (.seq (.w4 241724300749901422 92718678230238206 130535212331241033 154463115174807630) (.w4 135323233310676114 69880421573789354 130256417480706634 193166139268733726)) (.seq (.w4 126319117908250158 123923290659163734 129974912399117946 253405224624000910) (.w4 35965585956472458 129378832326791146 184863563800578230 74365248931370))) (.seq (.seq (.w4 193166006113079522 126319117905366730 143342229373783638 234542913491901590) (.w4 241724189071969902 224232399074037646 134197281931333298 130682615714090502)) (.seq (.w4 132265719181548246 3026266182588681 177262785742442158 129409853692382742) (.seq (.w4 159673412954033666 40463722267082766 233977343592431722 163049021119594498) (.w4 134197286227214942 123923290657069638 35962240112987770 127439593389363178))))) (.seq (.seq (.seq (.w4 140111546385766922 60589342090927074 163081396491324154 3026266182588681) (.w4 56791611792756246 167831213801539346 3730778331093366 74317966934030)) (.seq (.w4 16540659977487522 133215173241279018 126315991175073494 143342229369458254) (.w4 234542913491901590 128570917721935742 241724300749901398 233419864467148246))) (.seq (.seq (.w4 131276974681686510 128430729880082521 241720731626442446 143348796389527046) (.w4 151614582156631190 162766730072099210 85499074415756386 102110457453547102)) (.seq (.w4 58761880790961742 125897347833469654 60731698781947530 60026374963136186) (.seq (.w4 167833901393743690 27516264345177666 139967437226573934 140111546381571730) (.w4 60168293541288930 165119658 0 0))))))))
def a21 : List (Nat × Nat) := [(417,942193),(1714,1364653916394364990),(1666,4243246568649557139470),(418,130850541690945),(1758,747792252529504214152405966862),(1372,4421986230992596088573946226925582),(557,747781674428582586147127287822),(1158,526807287462145785233909069973401654083598),(1162,343039854191346573534434296261122472394758),(932,1282544570938085607649178902538),(1192,707811251895909311240201287274399134760968),(1259,159218636760363683701991666139366885649860400178119959388826451976)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 76830640642585 135462871269052694 131102380127490490 20763772561461098) (.w4 60589342112420378 127723353173200766 128567636465487494 130682491141951054)) (.seq (.w4 58906303376333526 143342229472480806 208753856522820758 233420303691351366) (.w4 235103681589746686 70379482186218 159667915380163726 133493577310604998))) (.seq (.seq (.w4 236654173455453910 253401689747430102 41068020003832830 102107017102826577) (.w4 58761880790961742 122801123089652438 128428080008436819 57492997130624082)) (.seq (.w4 41028982912778350 130959284630523350 70162613779109014 134060010480142518) (.w4 123923290759827174 58906496652870654 140108136278461990 225504194716179426)))) (.seq (.seq (.seq (.w4 128430730003284350 4293165557682062 21743948431167930 41873657080126022) (.w4 251149902723874834 126878911163993814 22306915580708430 134056553149566954)) (.seq (.w4 193165254579486843 123923290604505266 58055947084041838 134056552930541590) (.w4 257483609403752570 127439593355021918 236651325916256778 247487536845489710))) (.seq (.seq (.w4 78362973482061710 211321129084849745 78324670789392574 129412078414399858) (.w4 249323193099682762 128567636366921346 125891476604128846 22306915657125486)) (.seq (.w4 126175975127975470 186414025351958970 634596580200078 133637909680161398) (.seq (.w4 8377662399912662 4296562896601094 234542913491901306 186449845474886654) (.w4 60312552941096829 72414460790900406 69597623662086190 254386985358003794)))))) (.seq (.seq (.seq (.seq (.w4 4295609567218266 157838826273443350 41871174485610910 22025436255682574) (.w4 129978623216779898 134197286227611338 126319117908250158 128849094162190226)) (.seq (.w4 241718429520563650 143342229487947662 234542913491901590 145455825672248187) (.w4 128847101241790610 85077781048397250 140111546318786170 13588633373875170))) (.seq (.seq (.w4 94368460955127378 257483609487907902 58761880790961742 58906303376333526) (.w4 60450554679559335 32301291681159838 124200857157436026 32869936775109550)) (.seq (.w4 64530734757645954 58761880790305622 58906496652870654 129410051348958758) (.w4 247494095382322226 251150323725438542 211603483466242774 13440453768446870)))) (.seq (.seq (.seq (.w4 32869936775109550 123923458167344770 58906496652870654 122801011508448806) (.w4 251150323630804546 2181535458499286 236650174720449606 140108088828956098)) (.seq (.w4 174690496766745570 213576983457369462 16261633310918698 354066472305070) (.w4 3870403392634886 159670531214480042 775595970073142 64952470560505938))) (.seq (.seq (.w4 166564902906955342 27796875922185374 493571227844958 130252990240981214) (.w4 253405611025042518 128423089262366166 253964747018535546 185425637504782198)) (.seq (.w4 134056535854222754 123923290759827174 140111546318786170 257483609403759586) (.seq (.w4 125474628550461066 84656052766612346 233560379658930282 355234611659214) (.w4 129694601419882502 152066974283271810 125609211262213026 7818328688889902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58761880799874478 81143019813012478 22311150420821694 129412061294956166) (.w4 58902467965032994 247490973037563430 41170588031324046 42014394568481350)) (.seq (.w4 241720714555624966 75087423995219658 136164922471942118 139967368633978642) (.w4 63686309978378386 126172440477895510 41167487166645838 130397064799915746))) (.seq (.seq (.w4 143342229370373766 70722780541688982 60168293542856382 130816176308553386) (.w4 129412061294959174 58902467965032994 247490973037563430 70763149110873998)) (.seq (.w4 63686309978379177 130397064799914838 139543068744287878 129130569239039622) (.w4 241724300749901406 138420381549757587 203860702304867242 123923290670042670)))) (.seq (.seq (.seq (.w4 60589342126311682 99292129894271738 130819753942517430 111116187808766534) (.w4 58761880796073602 99333146906401494 64106018328090985 128426739962940838)) (.seq (.w4 64148487158173582 137716951799500681 114492594734829926 128708416745835894) (.w4 84657544201175898 130253801810496262 129693583633484886 125327543098737574))) (.seq (.seq (.w4 4434457328157786 235387398562578454 128849068397235942 125891476604128706) (.w4 257483609403755998 125474628550461066 60589342126316410 60026374974146986)) (.seq (.w4 236654078862364542 251150323730288198 211603483664685782 130675726460853194) (.seq (.w4 130259239416299526 134056527152480670 123923213355126502 140111546318786170) (.w4 257483609403759586 194432814285686410 128989281787124114 66080852979290390)))))) (.seq (.seq (.seq (.seq (.w4 128849068331436402 66922507572547010 139543068744289442 129130569239039622) (.w4 130397202213965258 251150323835143814 41448893304703347 16396911808156058)) (.seq (.w4 219341972030037042 247490702256970274 133634310598364710 251150323727669974) (.w4 68300025100963818 126877060004908470 129972868004775502 72973682763563602))) (.seq (.seq (.w4 31738062439127902 211116970411710 41589201335420602 128427216706667674) (.w4 130963373427592786 123079175065639438 134197286227611338 129130500519562886)) (.seq (.w4 140107951496433222 143342229479168994 110555530289061014 60732364501881110) (.w4 139548218409944858 129133867675356718 125047051673996870 92957826290353938)))) (.seq (.seq (.seq (.w4 123082091150773854 251150323725438542 212025000339413718 128987752929625962) (.w4 69878132231573542 125049224892586358 128423647587010322 128848926756635290)) (.seq (.w4 241724300749901250 215111474383443 152911910363792994 32869812066255766) (.w4 134056205056413314 35965650387406566 23436711208620010 123082091150773854))) (.seq (.seq (.w4 92964487898926990 254386997044676234 110556764141063798 149256803067432530) (.w4 81137204483660062 139543816068466366 130819393163953318 128567636362730054)) (.seq (.w4 257483609403755998 102105750149336546 129410064070151802 234539739575812738) (.seq (.w4 140107951496433066 92960940247161826 60591038717264527 130819393239060758) (.w4 140108093230619206 62103967826123746 120015785203404114 0))))))))
def a22 : List (Nat × Nat) := [(157,6936754981871232835699),(1666,517949694497120270),(874,63226281058319),(660,63226281148463),(163,130849601757231),(826,70728654485091204797120627),(852,1062213610733333432115355803658)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137156441372431117 140248804929900730 92961034631581590 124626793429667758) (.w4 116323530722449234 63685506751073394 123923290561252930 251150323631066718)) (.seq (.w4 236657244348947158 23014468663709098 124912378691519486 130254325964640175) (.w4 212025014204566986 66928078228096854 124627355994884354 116323530722449234))) (.seq (.seq (.w4 127442122989705930 129411236600808078 125045973536804418 124905618394126858) (.w4 257483609487907398 58761880790961742 36001277146503894 243124021924922961)) (.seq (.w4 129832418454602514 81841342824253562 143344986748030690 65094517950586006) (.w4 236654083266252658 35962381869975722 140111546318786170 194572920324201442)))) (.seq (.seq (.seq (.w4 69880288349719622 254951198094200634 80997729627999510 63265257041364662) (.w4 127723353121556806 128853028352233366 58761880780213698 140105267142526778)) (.seq (.w4 231128523118549718 775651820378878 239747288548442126 61998830056047518) (.w4 257483609487906362 112380682010955342 65094835778031226 78042886548950626))) (.seq (.seq (.w4 239788872625622926 140529425200387725 241718429520563798 111819239709544334) (.w4 60168740239771318 117167924477266210 51724233196899210 3737598652649090)) (.seq (.w4 101827865780489846 133354970136514058 129130929926508078 128853028365471302) (.seq (.w4 129552287617322434 122795251860308990 104078677836500618 129412039722863722) (.w4 241724300749899946 35681830354455439 74356669487262 145596906699300174)))))) (.seq (.seq (.seq (.seq (.w4 140389542435031886 58906496652873302 130394380446010490 236654083250914950) (.w4 78042886635061934 126495194499583886 124067030422457965 149397721063948702)) (.seq (.w4 254389777112960630 126877661308849794 135745463017345826 24139655508856714) (.w4 134617342614247786 99719827091031802 109708336163523386 71709055352376062))) (.seq (.seq (.w4 60448587403953870 82404309917436210 129130929926508078 58902420715412630) (.w4 122795251860311162 129409218027521850 241724300749899946 353602562984227)) (.seq (.w4 68335921149844222 81701949614657130 134197286179768598 58906496652873222) (.w4 65092881634626682 241720911923711586 130960482914343906 243131064620522054)))) (.seq (.seq (.seq (.w4 492604880258674 32581688509268886 124625449093891062 143344986748161766) (.w4 129552287617326230 129409913813009406 241724300749899946 130682521212584847)) (.seq (.w4 55525812002034298 112380681899017342 78042886735859338 82263636896189922) (.w4 129550651301364622 241724300749898750 132652133008836047 125893744383689810))) (.seq (.seq (.w4 35684072284556890 127019330615709402 494086636635250 78042886517234814) (.w4 3870287390770386 236654083265990702 51722128860447134 73798330421226)) (.seq (.w4 128426813097182670 129550651301366110 241724300749898750 185422618089819618) (.seq (.w4 54255742762255739 15980196788899378 16256685327063542 774066963285402) (.w4 3870416224976902 126171216428336338 78042886640307934 42156781273157210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 248053570709425882 248476281292001142 14568075997289214 256634825099513410) (.w4 143342710324009858 52283979176150666 185425457104231574 130394260142885214)) (.seq (.w4 140105267142526598 130960474419960802 63408815202605638 248475907634174314) (.w4 71951492913918 257483089798170062 58761880790961742 251150323643518562))) (.seq (.seq (.w4 35678530673547990 153193990998917122 127723353262068154 112380682135343082) (.w4 58761880709041762 236654078890282878 251150323730288198 40041001951664854)) (.seq (.w4 128712265001795598 67909628559688378 72130172732247642 65233949915153402) (.w4 247772310477934102 138841773774147154 125750047735612406 139405324938582782)))) (.seq (.seq (.seq (.w4 41308035581019582 127723348877968138 128853028365471238 112380682012790210) (.w4 58761880709041762 60730453271841066 130817091136587450 140108110409964102)) (.seq (.w4 118399255226031074 221738739926502314 220891475937662446 35680889756648442) (.w4 143345416238728194 58902420715412630 130394380446010490 60731862000404102))) (.seq (.seq (.w4 61152309249902266 98869062792189586 52288235439982254 129130569239039622) (.w4 55528315996409742 118398207146131458 221738739953765290 140389542438963802)) (.seq (.w4 58761880790961742 108721558794472762 126177362447763150 60026374974145422) (.seq (.w4 236654078890282878 251150323730288198 175573952098048726 101827874356138230) (.w4 137011318759035698 83530076724073754 220891437313098698 127723099756763262)))))) (.seq (.seq (.seq (.seq (.w4 129552287617322902 60167069542188030 60730745299207850 130817091136587450) (.w4 140108110409964102 55521916486360034 196508354996928514 81841342777723002)) (.seq (.w4 81138591698979054 76774148937812266 52288235441030862 129130569239039622) (.w4 83528689449635314 129411511452896866 129972073492710302 241718429520563514))) (.seq (.seq (.w4 225921197394694030 130537948237988702 105062663326471130 76774685924332866) (.w4 123923290658375486 60589342082270858 98869062792189586 52288235439982254)) (.seq (.w4 129130569239039622 125612050205443598 129411511449620070 130682521212617630) (.w4 112382520262591398 58761880709041762 32482552278224782 128987310609996517)))) (.seq (.seq (.seq (.w4 128426933130036122 130677307209489470 127720264997998174 128853028365471238) (.w4 129552287617322434 81136955307131902 52288235440506558 129130569239039622)) (.seq (.w4 140107805468592682 233942486897859554 242142664817318862 242284682388246382) (.w4 236654023049806210 257483609490525702 129973864409268946 130682521212620090))) (.seq (.seq (.w4 55522736648689798 112379861674033154 58761880709041762 32060339813158798) (.w4 52004256667867561 112380682135342598 58761880709041762 91557400674769622)) (.seq (.w4 31743895205349003 32021564669362182 91553371986003406 251150323835143166) (.seq (.w4 246467625159954410 351858801842942 251149902741963938 31280499200826518) (.w4 125474396720660962 233170933503954650 0 0))))))))
def a23 : List (Nat × Nat) := [(708,130270538627982872244478067),(255,942145),(370,1472740304229875742),(1656,705117242503461861081884211834774767222794)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211599344200260065 126313487214120590 133215409459108834 52182205534244558) (.w4 130395853666325525 128847423360403078 130115761590963650 241724300749898750)) (.seq (.w4 230041525847757847 130682641397911134 92399682405207430 128988826556501614) (.w4 128849094162189958 129552828849786306 71603695978026 220187775578865878))) (.seq (.seq (.w4 236657751169106942 118999272758680278 193868293308746022 128283996726565942) (.w4 125470290603088670 130397064799915526 143342534317901446 35965147872435350)) (.seq (.w4 94829259619635086 89305785654906473 179513636502310346 84238608890136378) (.w4 124061889255509602 58480410113279258 130254321563535986 130119665760671858)))) (.seq (.seq (.seq (.w4 140107951496430590 165685195887549410 187534556655193250 130819393239058106) (.w4 128849094162192966 130113601254788546 130254321563536958 257483609403758706)) (.seq (.w4 187575552105192150 243124021924925377 129832418454602514 65095334069209746) (.w4 143344986797706890 129551428673674390 159670531098480250 58758131169166462))) (.seq (.seq (.w4 140105267226938998 65133649563163618 31456351330306777 263532864764319822) (.w4 123923290664537830 129972039089720442 123781526669560454 128707154092163390)) (.seq (.w4 27657001789620598 157841935819800586 128426074243663666 633699041739134) (.seq (.w4 493854796875374 126313882359367274 45954576085749462 220187775763943402) (.w4 58761880764613630 94829547279030998 127300054110248109 139543068893972158)))))) (.seq (.seq (.seq (.seq (.w4 128425679046380166 13159365419273802 157844942306872778 12456111810351518) (.w4 492600536925346 148268707120350822 95634909393913658 126315888095465162)) (.seq (.w4 257483609490001494 130115787392354650 71603695978026 220187775578865878) (.w4 236657751169106942 243128341541657302 7529462117893730 58765759164517894))) (.seq (.seq (.w4 140105267226938998 31419875354942434 249316960985875350 128286208633540206) (.w4 164455588488874562 134338027977509578 35962399087464014 7536832467242894)) (.seq (.w4 43841512232094411 89159924149718654 143345222970969578 220187775645326486) (.w4 241724300749898750 64952470639248903 143345003845717586 130256327311563926)))) (.seq (.seq (.seq (.w4 251150323643521138 134620648698911446 137151553783404490 128283996759199362) (.w4 72695171348760142 108299337793604774 97884767896405678 134055423424662250)) (.seq (.w4 236654078960537318 128567636375834514 58761880790961742 57495595586358898) (.w4 220187775763943402 68329706436887550 41452033020727686 241720701670723078))) (.seq (.seq (.w4 257164245316731662 124203086304052506 123923290779226090 35965147872431730) (.w4 41451444496961422 241720714555624966 3588901607673546 166427081472147974)) (.seq (.w4 152070805509967450 125047850496231802 58761880790961874 35965147872431730) (.seq (.w4 21744060069515150 139404723625464222 133637909680161946 60271494158424790) (.w4 259033993909831350 58198870714288754 56791353987632702 128987310394905090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54679402680356462 138980355049063018 57495518306046342 133208399973647514) (.w4 130819590802443990 128567636362730054 123923290779226090 130256516224847482)) (.seq (.w4 251150323643521138 12068469523552982 217795521746241201 58198939399691458) (.w4 129133867675356734 128853028365471302 130113601254788546 140105267226938998))) (.seq (.seq (.w4 7533267635608546 150805688543911107 21041214553001458 98874560353337810) (.w4 60167752387464354 134195044186130110 130115589823205098 31736533521204222)) (.seq (.w4 212345479302658 139263986228199766 241718429520563030 21079268078456718) (.w4 99998166700986453 129412267463999954 99011960729180018 60449223069075674)))) (.seq (.seq (.seq (.w4 64530056282179434 493253391224702 125475375894169194 133349111843065278) (.w4 129130925622758958 128853028365471302 130113601254788546 124912185414976510)) (.seq (.w4 159670530985099478 236650453889385602 131101211812764374 118998787348729286) (.w4 134617544445728814 58202856496893570 141935490144341566 778018347354754))) (.seq (.seq (.w4 124060437446859954 140248804953886434 128853028365471302 220187775645322690) (.w4 124912185414976510 40607638148415702 241723858248990726 22170043683478723)) (.seq (.w4 57635950836123214 226943033231606226 68332017133880082 211601723670990442) (.seq (.w4 134056527381204562 257483609495375590 220187775645322690 7537120126632958) (.w4 159670530985100166 236650453889385602 139263745619204822 63687087419464899)))))) (.seq (.seq (.seq (.seq (.w4 16399866636473626 145036907501915606 95352545437093486 259028749744936830) (.w4 127723370353725134 257483609490001494 58761880790961742 35965147872431730)) (.seq (.w4 31736533638778766 40607638148415726 241723858248990726 110557222632787598) (.w4 128567636364039450 130113601254788546 251150323730547710 62137492145281750))) (.seq (.seq (.w4 80858289173630874 58761880750331106 60450219468197490 123923290659951858) (.w4 190073354864103310 130676534147451115 64952470517124182 145596683481322778)) (.seq (.w4 129412452135928394 124623546305807974 226939202237431818 129978945453753106) (.w4 95352545437091734 134197264748451710 128853028365471466 130113601254788546)))) (.seq (.seq (.seq (.w4 8375579246264534 139263745619201538 159674585546032338 236650453889385602) (.w4 140105267226938998 188625118726659042 217795015004325558 94085899334128490)) (.seq (.w4 74356742226026 11896232682921138 45951200343039118 128424283173490118) (.w4 126316132913585346 123923290779226090 35965147872431730 7533267644387214))) (.seq (.seq (.w4 212345479302658 259069908516798806 204988139697671781 179656461411880326) (.w4 31458662072651658 129972365444320702 128988818006411662 187537228099683610)) (.seq (.w4 68050907283656230 72975044241590682 60448510104636578 353697055311566) (.seq (.w4 60589320597472946 233980328685798558 133634310621171338 130819393234210534) (.w4 128567636375703046 259066463972429802 0 0))))))))
def a24 : List (Nat × Nat) := [(1285,1153024869371109422),(1332,8781569010176015474803),(53,7718027310),(690,135406702388345576394481726),(385,206720602660979),(1168,15274728339733576835167),(85,34897551422),(79,5801204949900589053437859472859143),(570,21742468620932259357322283029303846810451228065802),(1840,129184211270919476860572417654391107629628052952465255687977664516)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58761880790965441 35965147872431730 31736533638778766 212345479302658) (.w4 259069908516798806 95350299062636137 243827709433152110 233980328571241630)) (.seq (.w4 130115662842105546 124905618484563574 12033061734650298 129133867560540686) (.w4 243870259787927438 244955683777220205 3729545609020170 243831944280477738))) (.seq (.seq (.w4 128426903053468882 84937687789538910 257483609611505122 130256516224847482) (.w4 251150323643521138 212345479299286 259069908516798806 69881890418133729)) (.seq (.w4 129972726422506194 94090486419754454 21604040059717150 255649649745661570) (.w4 145598835139608702 133353015913942902 257483609487904474 42291845146938958)))) (.seq (.seq (.seq (.w4 85783315472254146 43420107290902582 130397253738237506 212345479300742) (.w4 220187775744541014 241724300749898750 54258135110026435 15411229689709098)) (.seq (.w4 54538772497236058 72222042947698 41589188438327306 233980328685797846) (.w4 234681086869835402 129412039820771382 84937687789930874 130819573621788130))) (.seq (.seq (.w4 130397206534098438 220187775645320838 124912185414976510 40607638049456342) (.w4 241723858248990726 236091119243074754 45956495932459522 27237228907790774)) (.seq (.w4 125328389264969322 98168729692868134 57633665786774294 351845868832446) (.seq (.w4 41589188420765370 133212029325217662 130819595097411286 143345055462788614) (.w4 220187775645326486 7537120126632958 212345479302658 259034724144709974)))))) (.seq (.seq (.seq (.seq (.w4 236091119348974134 130114554700041802 140105267226938998 219588414136851426) (.w4 72270673927543086 7533735677073182 72976259628732270 128987748527441806)) (.seq (.w4 90005568868779290 60589342106782410 129130569140473726 159670531151961282) (.w4 236650453889385602 57636333074711094 139121092471619594 257483609494720374))) (.seq (.seq (.w4 54536874306899574 140108132005380098 212414410003258338 129412039816447762) (.w4 15692683221340386 54396501730070002 130540916044006118 224412550253710950)) (.seq (.w4 90005568924618314 98166590799154666 187534552354981566 134056544443764606) (.w4 128567636366921450 7533426439687758 159670530982085366 236650453889385602)))) (.seq (.seq (.seq (.w4 54535890572876994 22029379275259906 141937646125121550 68328894557914726) (.w4 143345210091048818 35965147872435350 5179479537291150 129690280580550941)) (.seq (.w4 97185860816932330 71708771918224294 67203995435206910 64530056282179434) (.w4 130397064799915586 7530553112331910 212345479302658 19922259709985110))) (.seq (.seq (.w4 258042187171434358 128708232004308586 180819865004740494 69457938483972329) (.w4 125468426529998646 232716564613896062 13443292792557014 174025853715419710)) (.seq (.w4 123216996210115218 134197277637545678 130397064799915754 31736533526054534) (.seq (.w4 126171688753103086 12033061734650298 131101207406778950 129838207830392938) (.w4 127438643962249842 27654927252918210 133634495193089942 220187775763943402))))))) (.seq (.seq (.seq (.seq (.seq (.w4 241724300749898750 149358508962807954 139968691483252290 249041185570491166) (.w4 80997446162123950 100560188968339454 60167138196522702 216952694549841782)) (.seq (.w4 64530056228964182 27799573276199766 129130925622758866 58761880790961742) (.w4 40607638148419186 19921576600993798 353602642185766 139263990366405394))) (.seq (.seq (.w4 130260403249024726 251150323643521138 130502636054584022 143343878605440638) (.w4 220187775645326486 241724300749898750 130537347140979199 257483609489737342)) (.seq (.w4 220187775578869370 241724300749898750 64952470509751323 148270815938154066) (.w4 116185000857504794 99011041515473798 98166242872329918 90004589569444574)))) (.seq (.seq (.seq (.w4 57632158363749978 27654918609634830 127723232853433510 257483609501011858) (.w4 220187775639555662 126178822810174462 12033061734650298 19922259714710086)) (.seq (.w4 68367313169747826 190210548799704685 211461321273448394 133352556295034750) (.w4 140248804954017510 35962399087464014 12033061704631174 68332128790060226))) (.seq (.seq (.w4 97884759317350390 98025505384107902 129130569239039622 8416441769463694) (.w4 242279927666118209 140108024615997010 133634486492142562 148268711361970530)) (.seq (.w4 8343222246641642 60448591772059446 128570917721934562 241724300749901398) (.seq (.w4 183877684047413487 130677629283276958 8378405424662134 72695171384939074) (.w4 108299337775123762 98026647845537454 129130929917726254 128853028365471302)))))) (.seq (.seq (.seq (.seq (.w4 130113601254788546 140105267226938998 40607638148422626 241723858248990726) (.w4 33006889259206550 173744395836266786 61011932590707774 128424931756807502)) (.seq (.w4 126876248270376530 58477764512914774 128708416803897346 89300635831305742) (.w4 97183060428261862 138841533088205534 259027955180310386 236654078966173394))) (.seq (.seq (.w4 257483609490001494 58761880790961742 35965147872431730 133532068917350286) (.w4 249601687405926905 31744058429476462 84938989151653378 3734880058805334)) (.seq (.w4 43418917475516418 12033061734650298 58198939381861954 128567632168819498) (.w4 7533246055914054 123923290663749682 220187775641783922 130401140737377278)))) (.seq (.seq (.seq (.w4 251150323835143814 216245549809042311 127442677041923766 12596028884193218) (.w4 31740300150119566 129412065549290582 130674871917418594 58478202380684926)) (.seq (.w4 244672486470913598 128426886090523930 74944892314652242 159670754431273010) (.w4 7529822846911618 140389499587989038 257483609490001494 58761880790961742))) (.seq (.seq (.w4 35965147872431730 7572016839331726 130676692874894669 99714411197568570) (.w4 82124132000140866 78744529617881382 129833762625230214 36944731127746158)) (.seq (.w4 128853028365468714 130113601254788546 140105267226938998 7533293405412322) (.seq (.w4 58203005752937890 220187775763943402 241724300749898750 36804698068131151) (.w4 174820066 0 0 0))))))))
def a25 : List (Nat × Nat) := [(53,942142),(1377,96766352318495),(1875,7526834595251857006602),(1333,5006861694896928406652422739357023393978769455)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 143344102034576405 73817042540240022 128851087026882486 35962399085497794) (.w4 140111546318786170 263957147375180770 123923290598477558 251150323643518578)) (.seq (.w4 214239577719773910 207661155612034742 127722141981543118 58761880795287442) (.seq (.w4 130114060701863414 128988027704509438 140107951496435078 214240514133400546) (.w4 140248804895691854 123923290608176710 251150323643518578 27095927712357078)))) (.seq (.seq (.w4 134338023708231174 139126671738870486 40462030075137910 40920672427771418) (.seq (.w4 182891349028834017 130114060701863414 193869826611676158 251150323725438542) (.w4 241720486837159050 208613724718829194 92401138400690690 55943274198142450))) (.seq (.w4 40463271295254538 63410293832749498 128849270260567758 220187775645322690) (.seq (.w4 236654083250914302 140111546351685250 113191886442142690 150806281359658530) (.w4 140670845651454526 196683622949523382 109286127961444558 60448827933133538))))) (.seq (.seq (.seq (.w4 63267082538915058 130397567321705066 73817042540234374 128988027704512114) (.seq (.w4 58198733273634182 220187775611768450 241724300749898750 184404166616748010) (.w4 72697030983879630 66641045480736758 102106965643691882 94086960302722626))) (.seq (.w4 128988160848496566 128849094160881030 130113601254788546 241724300749898750) (.seq (.w4 139934165195492854 179655370431207298 129551067826032562 143344918073248718) (.w4 130397064799919254 125750043330807430 72975860290355414 60168293542856382)))) (.seq (.seq (.w4 236654078971545258 127725187119649106 241724300749901398 54537432538581907) (.seq (.w4 129975032603544130 36944993034902298 130676534003961426 127725715426186270) (.w4 128853028365471238 130256516224847298 7533293213784178 60589342082271974))) (.seq (.w4 236654079022141310 251150323730288198 143627366881794774 128849068358174666) (.seq (.w4 71847585290718658 130819753942779582 140108110409964102 32266211545521122) (.w4 33573499536343062 206254592499975798 36947544330802886 123780762170754070)))))) (.seq (.seq (.seq (.seq (.w4 143345231561166342 130397064799919254 220187775645320838 82545532667102206) (.seq (.w4 193870148725966526 129130569239039622 134376493847482254 162062196514688637) (.w4 187534200070020434 112383559523703146 129552824554291538 36944993034902242))) (.seq (.w4 128989827355182122 73819099778975818 143345029697310154 130397064799919254) (.seq (.w4 220187775645320838 98164628025705470 193870148725966526 129130569239039622) (.w4 124243394685898638 174589551036272225 129973933225477142 126315995410533982)))) (.seq (.seq (.w4 128853028365471278 7530553112333762 60589342082271490 139543051563895546) (.seq (.w4 128570917721937286 241724300749901398 102110572279074250 137012160550343474) (.w4 182190779843154258 112380875360114682 36525331865734762 127723099680080922))) (.seq (.w4 128853028365471638 130113601254788546 60026374889079806 79870751642159402) (.seq (.w4 193870148725966526 129130569239039622 81142538877079438 128423368396671199) (.w4 249463977776057938 98870604634853258 61294494096885422 153199741880829642))))) (.seq (.seq (.seq (.w4 121812284167622362 79872491129998030 60731222080425550 130821411873687226) (.seq (.w4 124204774225812038 130397253665492470 35965147872429702 97362534410030990) (.w4 137012667409567617 127723353191549646 35962399026777722 60589342121330470))) (.seq (.w4 236654079022141310 81138913811041862 251150323684413038 69597867416853206) (.seq (.w4 129550002759997610 124203270988564738 139543068744288250 129133867675358598) (.w4 128853028365471302 140105267143052738 193901304587426786 204002917329870161)))) (.seq (.seq (.w4 58197947242580690 254103384330667710 129133867675357054 125755665443130950) (.seq (.w4 129832946614995334 69596940788106274 36806819642150482 130399199357111906) (.w4 7530553112331910 123923290779226090 241759197462597518 58476484434137081))) (.seq (.w4 130538893301187806 164454480338030154 98166625159157414 125049096162053750) (.seq (.w4 128425550257523078 92395297245038978 37510477049038898 84235340332338798) (.w4 130113601254790534 257483609377276926 251150323725438542 7139)))))))
def a26 : List (Nat × Nat) := [(1377,1441907),(1717,1130611),(1784,165627966000010228293230596)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : ReplayFast.Good4 f s26) : ReplayFast.Good4 f s27 := ReplayFast.splice4 h ok26

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s27 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  have h24 := step23 h23
  have h25 := step24 h24
  have h26 := step25 h25
  have h27 := step26 h26
  exact h27

def outDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28125020a039406280a5010a019402280250009ff93fe27fa4ff09fd93fa27f24fe09fb93f627ea4fd09f993f227e24fc08509052209640547f90f6c1e623a586e48d6118c22c785440a7314b2284449608d6119a22a841b07cb0e621ca8392871f0cb2195032906320c4e160c2a0053e0a7814e816b82d2 else 0x28a8514ca29145128a0513ca27144d2898512ca2514492890511ca231441288050fca1f143d287850eca1d1439287050dca1b1435286850c4a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0e941b28345064a0c1417282c5054a0a141328245044a08140f281c5034a05940a) else (if page < 3 then 0x2928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b1455 else 0x29aa5350a6994d229a25340a6794ce299a5330a6594ca29925320a6394c6298a5310a6194c229825300a5f94be297a52f0a5d94ba297252dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b1495)) else (if page < 6 then (if page < 5 then 0x2a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ee29da53b0a7594ea29d253a0a7394e629ca5390a7194e229c25380a6f94de29ba5370a6d94da29b25360a6b94d6 else 0x2aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295232a445484a90151f2a3c5470a8d951a2a325460a8b9516) else (if page < 7 then 0x2b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac9558 else (if page < 8 then 0x2bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc9598 else 0x2c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d8)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116202c3e5878b0e961c2c365868b0c9618 else 0x2d305a5cb4b16952d285a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d1659) else (if page < 12 then 0x2db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d1699 else (if page < 13 then 0x2e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d9 else 0x2eb05d5cbab17552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d1719))) else (if page < 16 then (if page < 15 then 0x2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad1759 else 0x2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b) else (if page < 17 then 0x30346064c0c1817302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db else (if page < 18 then 0x30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307460e4c1c1837306c60d4c1a1833306460c4c18182f305c60b4c16182b305460a4c141827304c6094c12182330446084c10181f303c6074c0e181b else 0x31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b else 0x32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db) else (if page < 22 then 0x32b46564cac195732ac6554caa195332a46544ca8194f329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b else (if page < 23 then 0x33346664ccc1997332c6654cca199333246644cc8198f331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b else 0x33b46764cec19d733ac6754cea19d333a46744ce819cf339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b))) else (if page < 26 then (if page < 25 then 0x34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db else 0x34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b) else (if page < 27 then 0x35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b else (if page < 28 then 0x35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b else 0x36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x36b46d64dac1b5736ac6d54daa1b5336a46d44da81b4f369c6d34da61b4b36946d24da41b47368c6d14da21b4336846d04da01b3f367c6cf4d9e1b3b36746ce4d9c1b37366c6cd4d9a1b3336646cc4d981b2f365c6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b else 0x37386e6cdcd1b9937306e5cdca9b9437266e48dc89b90371c6e34dc61b8b37146e24dc41b87370c6e14dc21b8337046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84db01b5f36bc6d74dae1b5b) else (if page < 32 then 0x37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d else (if page < 33 then 0x3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd else 0x38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d))) else (if page < 36 then (if page < 35 then 0x393a7270e4d9c9a39327260e4b9c963928724ce491c913920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d else 0x39be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd439a67348e689ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e) else (if page < 37 then 0x3a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce0 else (if page < 38 then 0x3abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d20 else 0x3b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d703ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac67588eb09d60)))))) else (if page < 58 then (if page < 48 then (if page < 43 then (if page < 41 then (if page < 40 then 0x3bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da0 else 0x3c40787cf0f1e1d3c38786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de1) else (if page < 42 then 0x3cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e523ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f111e21 else 0x3d427a80f4f9e9e3d3a7a70f4d9e9a3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f459e8a3d127a20f439e863d0a7a10f419e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e62)) else (if page < 45 then (if page < 44 then 0x3dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea2 else 0x3e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0a7c10f819f023e027c00f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bd0f799ef23de27bc0f779eee3dda7bb0f759eea3dce7b94f721ee3) else (if page < 46 then 0x3ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f543ea67d48fa89f503e9e7d38fa69f4c3e967d28fa49f483e8e7d18fa29f443e867d08fa09f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f27 else (if page < 47 then 0x3f527ea0fd39fa63f4a7e90fd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f68 else 0x3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa)))) else (if page < 53 then (if page < 50 then (if page < 49 then 0x405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea else 0x40d481a5034206740cc8195032206340c48185030205f40bc817502da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a) else (if page < 51 then 0x415882ad054a0a8414e8299052a0a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b else (if page < 52 then 0x41d883ad07520e941d0839d07320e541c8838d07120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c54188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad else 0x425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07920f141e083bd07720ed))) else (if page < 55 then (if page < 54 then 0x42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d else 0x435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d) else (if page < 56 then 0x43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad else (if page < 57 then 0x445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed else 0x44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d))))) else (if page < 68 then (if page < 63 then (if page < 60 then (if page < 59 then 0x45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d else 0x45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad) else (if page < 61 then 0x465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462c8c55189a31246228c41187a30e461a8c31185a30a46128c21183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed else (if page < 62 then 0x46dc8db51b6236b46d48da51b4236746cc8d951b2236346c48d851b0235f46bc8d751ae235b46b48d651ac235746ac8d551aa235346a48d451a8234f469c8d351a6234b46948d251a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce519c2337466c8cd519a233346648cc5198232f else 0x47608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c6a38c47168e291c4a388470e8e191c2a38447048e051c0237f46fc8df51be237b46f48de51bc237746ec8dd51ba237346e48dc51b8236f))) else (if page < 65 then (if page < 64 then 0x47ea8fd11f9a3f247e28fc11f7a3ee47da8fad1f523e847ce8f991f223e347c28f811efa3de47ba8f711eda3da47b28f611eba3d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b1 else 0x487c90f521e243a487290e121ba436486890cd2192431486090bd217242c485690a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b48149025203a4064808900520023ff47fc8ff51fe23fb47f48fe51fc23f6) else (if page < 66 then 0x49169229244a488490c921524224834902920123ea47c48f691e923ca47748ec91d1239a47248e091bd236a46c48d691a9234246748cc9195232246348c2918122fa45e48b8916d22d245948b0915d22aa45448a69149228a450489e9139226a44c48969129224a448488e9119222a44348849105220243f else (if page < 67 then 0x499a9331265a4ca49929321263a4c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba4964928924d2492491491e9239246a48c else 0x4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca9391271a4e249c2938126fa4de49ba937126da4da49b2936126ba4d649aa9351269a4d249a29341267a4ce)))) else (if page < 73 then (if page < 70 then (if page < 69 then 0x4a9a95312a5a54a4a9295212a3a5464a8a95112a1a5424a82950129fa53e4a7a94f129da53a4a7294e129ba5364a6a94d1299a5324a6294c1297a52e4a5a94b1295a52a4a5294a1293a5264a4a9491291a5224a42948128fa51e4a3a947128da51a4a32946128ba5164a2a9451289a5124a229441287a50e else 0x4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5524aa295412a7a54e) else (if page < 71 then 0x4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e else (if page < 72 then 0x4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de4bba97712eda5da4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce else 0x4c9a9931325a64a4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e))) else (if page < 75 then (if page < 74 then 0x4d1c9a35346268b4d149a2534426874d0c9a1534226834d049a05340267f4cfa99f133da67a4cf299e133ba6764cea99d1339a6724ce299c1337a66e4cda99b1335a66a4cd299a1333a6664cca9991331a6624cc2998132fa65e4cba997132da65a4cb2996132ba6564caa9951329a6524ca29941327a64e else 0x4dee9bd937a26f34de09bbd37726ed4dd89bad37526e94dd09b9937226e04dbe9b7136d26d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b0935fa6bd4d789ae5358a6b04d5e9ab535226a04d389a6934ca6984d2e9a5934aa6944d269a45348268f) else (if page < 76 then 0x4ea29d413a7a74e4e9a9d313a5a74a4e929d213a3a7464e8a9d113a1a7424e809cfd39f273d4e769ce939ca7374e6c9cd539a27334e649cc5397a72e4e5a9ca1393a7244e469c8938ea71b4e349c6538c27164e2a9c51389a7124e209c3d387270d4e189c29383a7054e049c0538026ff4dfc9bf537d26f9 else (if page < 77 then 0x4f309e5d3cb27954f289e4d3c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e113c1a7824f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b327654ec89d893b0275f4eba9d713ada75a4eb29d613aba7564eaa9d513a9a752 else 0x17ad2f175b86bed544ba9615406aafd5e92c93514eaa096a92d6b5cb0be1d4712d0d5dac9fcd3f027ca4f909f0d3dfa7ba4f669e953cf279d4f389e6d3cd2799)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10338 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10338)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 34, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4962) : wantedMask i=outRhs i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
    · by_cases he0_9 : i<576
      · by_cases he0_4 : i<256
        · by_cases he0_2 : i<128
          · by_cases he0_1 : i<64
            · have h := outPg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · have h := outPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
          · by_cases he2_3 : i<192
            · have h := outPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
        · by_cases he4_6 : i<384
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
          · by_cases he6_7 : i<448
            · have h := outPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · by_cases he7_8 : i<512
              · have h := outPg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
      · by_cases he9_14 : i<896
        · by_cases he9_11 : i<704
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
          · by_cases he11_12 : i<768
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
            · by_cases he12_13 : i<832
              · have h := outPg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · by_cases he17_18 : i<1152
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
              · have h := outPg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
        · by_cases he19_21 : i<1344
          · by_cases he19_20 : i<1280
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
          · by_cases he21_22 : i<1408
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · by_cases he22_23 : i<1472
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
          · by_cases he26_27 : i<1728
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · by_cases he27_28 : i<1792
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := outPg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · by_cases he37_38 : i<2432
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := outPg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
        · by_cases he43_45 : i<2880
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_53 : i<3392
        · by_cases he48_50 : i<3200
          · by_cases he48_49 : i<3136
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
          · by_cases he50_51 : i<3264
            · have h := outPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · by_cases he51_52 : i<3328
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
        · by_cases he53_55 : i<3520
          · by_cases he53_54 : i<3456
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
          · by_cases he55_56 : i<3584
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
            · by_cases he56_57 : i<3648
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
        · by_cases he58_60 : i<3840
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · by_cases he66_67 : i<4288
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
      · by_cases he68_73 : i<4672
        · by_cases he68_70 : i<4480
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
          · by_cases he70_71 : i<4544
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
            · by_cases he71_72 : i<4608
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases he73_75 : i<4800
          · by_cases he73_74 : i<4736
            · have h := outPg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
          · by_cases he75_76 : i<4864
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases he76_77 : i<4928
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1
  intro f
  dsimp only
  intro hr hi
  have h := CollectiveLeaf.allReplay (CollectiveLeaf.seedInit f hr hi)
  intro i hiOut
  change ReplayFast.Sat f (CollectiveLeaf.wantedMask i)
  rw [CollectiveLeaf.outEq i hiOut]
  unfold CollectiveLeaf.outRhs
  split
  · exact hr _ (by assumption)
  split
  · exact hi _ (by omega)
  exact h _
