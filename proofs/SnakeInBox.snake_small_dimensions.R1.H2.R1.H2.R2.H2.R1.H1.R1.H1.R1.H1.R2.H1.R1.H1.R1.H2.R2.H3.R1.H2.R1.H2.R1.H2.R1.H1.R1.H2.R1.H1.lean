import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4241080410103040410003f00fb03cc0eb03a40dd03700db03680d903600d703580d503500d203380cb03200c503100b202c40af02ac0a7028409a0250093024008f022c08a0224088021807a01e4071017405b0168055015004d010803f00f803b00ac024006c01a00640180058014 else 0x87021b0860216084420b08202070810203080820108001f907e01f707d81f507d01ef07b41ec07ac1e507801a806981a506901a306681990660197063818b0610183060816e05b0164057815c053414204fc13d04f013904dc13604d013304c413004bc12e04b0129049c124048810d) else (if page < 3 then 0xbe82f90bd82f20bbc2e90b842dd0b5c2d30b442d00b342cc0b2c2ca0b242c80b1c2c60b142c40af82b80adc2b50ac82af0ab82ac0aa42a80a982a50a8c2a00a7c29d0a582950a502930a3827909d027009bc26e09a826909a0264098c2620978258094c252092024708fc23908d4227 else (if page < 4 then 0x12c84af129c49c12584941238488120c47c11ec47811d8475119445a1160457114844f113044a1120442110443210bc41b105c416103040b102840910203d80f583d30f383c10f003b50eb43ac0e7438a0e243880e1c3860de03750c903140c4c3050c103030c083010c002fe0bf42fc else 0x160057f15f857d15f057815b456c15a85671594563158055f157855d153854d1530546150454014fc53e14f453c14ec53a14e453814dc521147851c1460514144c511144050c142c50a1424507141850513f44e913a04e713984e4135c4d3132c4c113004be12f44bb12e84b912e04b6))) else (if page < 7 then (if page < 6 then 0x195c653194864f193064a190463f18d463318c863018b8628189c6251868616185060d183060b180460017fc5fe17f45fc17e85f917e05f317c85f017ac5ea17a45e4178c5de17645d717545d117205c717085bb16d85b516d05b316c85b116b05aa16a059e164058516105831608581 else 0x1bb86ed1ba46e81b9c6e61b946e41b786dd1b606d71b506d31b486cc1af06bb1ae86b91ae06b71ad86b31ac86b11ac06ac1aac6a71a906a21a7869a1a646961a546931a4868e1a246871a186831a0868019f067419cc67119c066a19a46681998665198c6621984660197c65d196c65a) else (if page < 8 then 0x1f347ca1f207c61f147c41f0c7be1eec7ba1ee47b41eb87a71e5c7941e487901e147821dd876e1d7c7591d5c7551d5074c1d287481d107431ce07351cd07331cb07261c947241c8c7221c8471a1c647181c5c7161c547141c4c7121c4470f1c3070b1c287091c1c6f81bc86f11bc06ef else (if page < 9 then 0x22a48a8223488c222c88a2224888221c885220c882220487521d087321c887021bc858215c856214484f211883520d082b209c821207c8172050810203880a201c80620088011ffc7fd1ff07fb1fe87f91fe07f71fd87f51fd07f11fb87e71f987e51f807dc1f687d91f5c7d61f447d0 else 0x257495c256c95925609562544950253493e24f492f24b892d24b092b24a891d246c91a2464918245c91624549142448911243890d242c90a240490023c48ef23b88ed23b08eb23a88e923a08e1236c8da23648d823588d523508d323488cf23388cd23308cb22ec8ba22d88ac22ac8aa)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x28f0a3a28dca3228c4a3028bca29289ca21287ca1b2850a0f2838a0d2830a0a281c9ed27ac9e327889e127809df27789dd276c9d727589d527509d227409cd271c9b926c09ac26a89a5268099f267899d267099b2668998265c996265497c25cc97225c497025bc96e25b496c25ac96a else 0x2b14ac42b0cabc2aeca8f2a38a8d2a30a8b2a24a872a18a852a10a832a08a8129fca7e29f4a7c29eca7a29e4a7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592944a4d2920a472918a452910a422900a3f28f8a3d) else (if page < 13 then 0x351cd44350cd4234e4d383454d14344cd053410d0033fccfe33f4cf933e0cf733d8cf533c4cf033bccee33acce53390cd932b4cac32acca53290b302cbcb2c2cacb2a2ca4b282c94b242c8cb222c84b202c74b1c2c6cb1a2c40b0f2c38b0a2c24b052c10b032bf8afd2bc8af12b38acc else (if page < 14 then 0x3c04efc3becefa3be4ef83bccef23bc4eee3ba0ee73b6ceda3770ddb3768dd73758dd53750dd33740dce3734dcc372cdc83718dc536f4dbc36ecdb736d8db336c8db136b0dab368cda23684d7435ccd6f35b8d6d35b0d6b35a0d673594d64358cd60357cd5d3564d54354cd523538d48 else 0x3ff4ffc3fe4ff83fdcff63fd4ff43fc4ff03fbcfee3facfda3f64fd83f5cfd33f48fd13f40fc93f20fc53efcfbe3eccfb23eb8fad3eb0fa73e98fa53e90f9f3e74f9c3e60f903de8f793de0f773dd8f733dc8f713dc0f6f3db8f6b3da8f693da0f633d70f5b3d58f523d44f073c0cf02))) else (if page < 18 then (if page < 16 then 0x4fe13f74fd93f54fd13f34fc13ee4fb53ec428508541f907d41f107941e107741d107341c907141a906941a10654191063418105f417905d41690594161057415904f413904d412904941210454111043410903f40f903d40f103b40e103740a10274099023408900540110003ffcffe else (if page < 17 then 0x51a54675199465518d462518545a5165458515d456514d451514144f513944c512d44a51254485115444510944050fd43e50f543a50e143750d943350c943150c142f50b942d50b141e5065418505d4165055414503d40e502540850194055011403500940150013ff4ff93fd4ff13f9 else 0x53d14f053b94ed53ad4ea53754da53614d753514d0533d4ce53254c853114c252f94bd52f14b952c54b052b94a8529d4a3528949d526d49a525d4965255494524d4925245490523d48e523548b52294895221487521948552114835209481520147551d147351c947151c146f51ad46a)) else (if page < 19 then 0x5615584560958055f957d55d557455cd57255bd56c55a956955a156755995625585560557d55d55715565555554554d552553d54c552d54955215475519544550d54154fd53d54f153b54e553854dd53654d153254bd528548d522548151f544d5125415504540d50154014f953e14f6 else (if page < 20 then 0x584d612584160f582960158015ff57f95fd57f15f957e15f757d95f457c55ed57b15e757895e1577d5dc57695d957615d757555d457415cf57355cc572d5ca57195c457095c056fd5bc56d15b356c95af56b95a6569159b56695995659595564d592564158f563958d563158b5621586 else 0x5ac96ae5ab16a55a8569f5a7969d5a596925a4168e5a3568c5a2d68a5a256885a196855a0568059c567059b966d59b166b59a5664598165f5975659595d6555951653594964e5931649591d6455911643590163f58f963c58dd63658d563458cd63058bd62e58a9628588961e587561c))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x5d1d7465cf573c5cd17315cb972b5ca17265c917235c8571e5c7171a5c657165c557125c457105c3570c5c297075c197055c016ff5bf56fb5be56f85bdd6f55bd16f35bc96f15bb96eb5ba96e25b756dc5b6d6da5b616d75b516d05b3d6ce5b196c45b0d6c25af56bc5aed6ba5add6b5 else 0x5f417ce5f317cb5f297c95f217c75f197bc5ee17b55ecd7b15ec17af5ea97a95ea17a55e8d79c5e6d79a5e657985e597955e517925e4178f5e3978d5e317865e157825de97795ddd7765dd17725dc57705dad7685d9d7665d917605d7d75d5d6d7595d617575d597555d4d7505d3974d) else (if page < 24 then 0x61518536149851614184f613584961218476115841610183f60f983d60f183960e183660d183260c582f60b182960a1826608181d607181860598156051813604180e602d808601d8015ffd7fe5ff57fb5fe17f55fd17f15fb97ed5fad7ea5f9d7e65f957e45f857df5f797dd5f717d5 else (if page < 25 then 0x63b98ea638d8df63658d6633d8cd63318c8631d8bd62ed8ba62e18b762d98b362c18af62b98ad62b18ab62a98a962a18a662958a462898a1627589c626989962618976259895624988e623188b621d88461f187b61e987961c987161b986c61ad86a61a1867617985d6169859615d855 else 0x668599f66699986659993664198f663998c6625987660597d65e597665cd97065bd96e65b1968659d965657d95e6571959655d94d6531944650993e64ed93964e193764d193364c993064b592a649d925647991c646d919643d90e64359076419905640d90163fd8fa63c98f163c18ef))) else (if page < 29 then (if page < 27 then 0x6939a4d6931a4a6911a416901a3f68f9a3d68eda3a68e1a3768d9a3168ada2a687da1d686da1a6855a13683da09681d9fc67ed9fa67dd9f367ad9e9679d9e567819dd676d9d767519d267459d067299c9671d9c667099bc66ed9ba66e19b766d59b266c59b066b19aa66a19a666919a2 else (if page < 28 then 0x6bedafa6be5af86bddaf56bd1af26badae96ba1ae26b81adc6b49ad06b3dacd6b2dac96b21ac76b19ac56b11ac36b09ac06ae5ab86addab66ad5aaf6ab9aad6ab1aa36a89a9f6a79a9d6a71a996a61a976a55a936a49a8f6a35a8a6a19a7e69e1a7469b5a6b69a5a686995a646971a50 else 0x6e3db8e6e31b8b6e29b866e15b796dd9b756dcdb726dc1b6e6db5b666d3db4c6d2db456d11b436d09b416cf9b3d6cf1b3b6ce9b386cddb366cd1b336cc9b306cbdb2e6cb5b2c6cadb2a6ca1b256c91b236c89b1f6c6db1a6c61b146c45b106c3db0d6c31b0b6c29b036c05afe6bf5afc)) else (if page < 30 then 0x70f9c3b70e5c3270c5c2e70b5c2c70a9c297099c257091c237085c1f7079c1d7071c1b7039c0c7005bff6ff9bfd6fedbf96fd9bf46fcdbef6f95be46f7dbde6f71bda6f65bd86f55bd46ef5bbc6ee9bb86ed5bb46ecdbb06eb9bad6eb1bab6ea5ba86e9dba66e95ba16e6db966e55b94 else (if page < 31 then 0x72fdcbe72f1cbb72e9cb772c9cb072bdcad72b1caa72a5ca8729dca47285c9f7279c9a7265c98725dc967255c8f722dc8a7225c857211c8271edc7871ddc7671d5c7471cdc7171a9c68719dc637189c617181c5f7179c597151c51713dc4d7131c4a7125c48711dc467115c427101c3f else 0x74d5d3174c1d2f74b9d2d74a9d29749dd257481d1f7479d1d7471d14744dd127445d10743dd0c7421d07740dd027401cfe73f1cfb73e9cf873d1cf273c5cf073b5cea73a5ce77399ce57391ce37385ce07379cdd7369cd97361cd67355cd37345cd07331ccb7321cc77319cc57311cc2)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x76e5db776cddb276b9dac76add9e766dd99765dd907635d887619d85760dd827601d7f75f9d7d75f1d7975e1d7775d9d7575cdd7275c5d7075bdd6e75b5d6c75a9d5d7571d5b7569d557549d517541d4f7531d4b7529d497521d477515d4474fdd3e74f5d3c74edd3a74e5d3874ddd36 else 0x78f1e3b78e5e3878dde3678d5e3478cde3278c5e3078bde2e78b5e2c78ade2a78a5e217881e1f7879e1d7871e1b7869e177855e0177e1df777d9df577cddf277c5df077bddeb77a5de8779dde57791ddc776ddd97761dd57751dd37749dcf7735dca7721dc77719dc5770ddbf76f9dbd) else (if page < 35 then 0x7a81e9f7a75e9c7a6de9a7a65e967a55e947a4de907a39e8c7a29e897a1de867a11e827a05e8079fde7e79f5e7a79e5e7779d9e7579d1e7179c1e6f79a9e6979a1e657991e637989e60797de5a7961e567955e547949e4f7939e4c792de4a7925e48791de467911e437909e4178f9e3d else (if page < 36 then 0x7c89f1f7c75f1b7c55f147c49f0e7c35f0c7c21f077c19f057c11f007be5ef87bd9ef57bd1ef27bbdeec7badeea7ba5ee87b9dee67b91edf7b79edb7b65ed87b55ed47b49ed17b41ecd7b31ecb7b25ec07af9ebc7aedeb87ad5eb47acdeb27ac5eb07ab5eaa7aa1ea77a95ea47a8dea2 else 0x804200d800e0007ff9fee7fa5fe37f71fda7f45fcf7f1dfc57f09fc17efdfbb7ebdfac7ea5fa27e85f9f7e79f9d7e71f9b7e69f947e21f877e15f817dd9f757dc1f6d7dadf657d89f5f7d79f5b7d65f587d5df567d55f547d4df527d45f507d3df4c7d2df497d05f3e7ce9f327cb1f23))) else (if page < 40 then (if page < 38 then 0x834a0cf833a0cd83320cb832a0c983220c7831a0c583120c082d20ac82a60a8829e0a5828e0a0827e09e827609c8262095824e085821208381f207381be06e81b606c81ae06a81a6068819e0668196064818e062818605d81720558142049810a03480be02e80b602780820178052011 else (if page < 39 then 0x858a160857615c8556154854a151853e14e850213984de13684d213284c212d84b212b84a6128849e124848e122847e11d847211b846a1198462117845a115844e1128446110842a109840e102840610083fe0fe83f60fc83e20f583d20f383ca0f083ae0ea83960e283860df836a0d9 else 0x882220588021fe87f61fc87e21f787d61f287c61ef87ba1ed87b21eb87aa1e8879e1e3878a1e0874e1d287421cf872a1c9871a1c4870e1bc86ee1ba86de1b686d61b486ce19e867619c866e19a8666198865e1968656194864a18a861e18585e617485ca17185c216e85aa168859a165)) else (if page < 41 then 0x8b2a2c98b222c68b162c38b0a2c18b022bf8af62bc8aee2ba8ae62b88ade2b68ad62b18aba2ac8aaa2a98aa22a78a8a2a08a7e2988a4e2928a462908a3e28d89e227689ce26e89b62698992263896a257895a2558952251893e248890a23b889e224888e21a884e211884220f883620c else (if page < 42 then 0x8d4234f8d3a34d8d3234b8d1e33a8ce23348cce3328cc63308cbe32e8caa3288c9e3258c8e3108c3e30d8c3230b8c263088c1e3058c123028c022ff8bf62fc8be62f18bc22ef8bba2ec8bae2ea8b9e2e58b8e2e18b822df8b762d88b5e2d58b522d38b4a2d18b422cf8b3a2cd8b322cb else 0x24268f9e3c18ef63ba8ee63b88ede3b68ed63b48ece3b28ec63b08ebe3ae8eb63ac8eae3aa8ea63a88e9e3a68e923a38e723828e0637e8de63788dde3768dd63748dce3728dc636f8dba36d8dae3698da23678d963648d8e3628d8635e8d7635c8d6e35a8d5e3568d4a351))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2749 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 61, refAt (2688+i.val)<9255 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2749) : refAt i<9255 := by
  by_cases he0_21 : i<1344
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := inPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := inPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := inPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · by_cases he3_4 : i<256
            · have h := inPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := inPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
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
        · by_cases he18_19 : i<1216
          · have h := inPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · by_cases he19_20 : i<1280
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
            · have h := inPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
  · by_cases he21_32 : i<2048
    · by_cases he21_26 : i<1664
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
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
      · by_cases he26_29 : i<1856
        · by_cases he26_27 : i<1728
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
    · by_cases he32_37 : i<2368
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
      · by_cases he37_40 : i<2560
        · by_cases he37_38 : i<2432
          · have h := inPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
        · by_cases he40_41 : i<2624
          · have h := inPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4201, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2749) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4201, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 370353975617596145 306325109973919234 346567312844067558 216948210620630542) (.w4 383302717915079834 329231975772924654 369651087110111866 189788315152092974)) (.seq (.w4 104087177681380202 306326445915966442 170226594363934202 92258528224155398) (.w4 41307752131922346 346576693290402954 44967291904271514 118020158738606830))) (.seq (.seq (.w4 121951617440484242 371905434028019498 215689145492744919 113796384843538571) (.w4 215962360939358210 24147648442863414 104641597596830454 166005917162999506)) (.seq (.w4 84658201401960602 293089992075445762 40744750694075786 41307717750294510) (.w4 339680817302055242 81706987667656298 265370028484922282 75087476828875010)))) (.seq (.seq (.seq (.w4 22458746977855742 101966893833325446 87329211414545922 41449241217665318) (.w4 40886737946084502 41167177834235014 42012835658925198 82966276385211558)) (.seq (.w4 283384250875978354 342355101220278070 293089992163266086 363184438279212426) (.w4 189648556835374967 105203804491419346 82403442597634674 84664046792148122))) (.seq (.seq (.w4 110131253017380354 328527644086046246 54118166567784590 331516153157232722) (.w4 232150513694875726 53701975609117514 40885496693851474 155869949069566390)) (.seq (.w4 136587383942615378 121950551973112462 101972644821796058 384149595430136534) (.seq (.w4 136834075312335178 318002443177895938 52285233240017326 27524334472078102) (.w4 82975510773301250 292243445555596206 15834618933743950 45396784391334566)))))) (.seq (.seq (.seq (.seq (.w4 273105169970693510 121960808618724178 371905434028019498 40892354962630738) (.w4 72974941397130826 363174422383235410 137016885216708039 365707882068248006)) (.seq (.w4 385833475943115430 110138782108683658 34386293423410726 133498688528908290) (.w4 104640773206904622 386118365361407086 216949421863013318 136589454397343234))) (.seq (.seq (.w4 384146863573510798 77346410451504186 371909260524848266 53275691385530239) (.w4 105210775237103982 23161683047129223 326022418434428522 177972434690706346)) (.seq (.w4 104218560695699874 52426365922249062 41307717750294962 342345183855446294) (.w4 310258325009141902 329370789115924266 104638324771721706 136733275343757670)))) (.seq (.seq (.seq (.w4 104219376722584562 137149449104329062 82404116924665382 41307717789877754) (.w4 82968471021233666 383302718003552882 129805030628076246 5700484712177738)) (.seq (.w4 101967490762085338 291080485657192530 129839754124525898 71208415593078) (.w4 133492546674560818 72983303544966958 84663479945602258 127441981174776258))) (.seq (.seq (.w4 41450156044397222 40886600644887702 121950560839599238 383302718090447158) (.w4 305334600365058774 323812859842992150 107313552729640757 355723319890486258)) (.seq (.w4 40887206114170630 342345201035183258 383302718003554982 365710549039524566) (.seq (.w4 298690991603919178 36665326514537562 386121088566232174 383302717851904678) (.w4 273105169976329482 363184438354053970 131943034063071967 197393971989513362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34974432249845638 73592252203870 105210388896752942 67203269863870606) (.w4 84658360362147954 15844664910611970 49752087618323146 101972644821796058)) (.seq (.w4 385836010131363862 298761586915741066 75796842028402153 148127462809994742) (.w4 83676762915675526 49752353643497498 298688461868172506 386121625224545390))) (.seq (.seq (.w4 25132497243545170 104219999560601402 84658360362150566 216958535770377610) (.w4 371902174150200146 11619777735665746 273667858231266466 86775379722963870)) (.seq (.w4 106047538209951898 306324560158851710 50036251014406770 81277525340922442) (.w4 53835093707785838 42011413812938550 41870671986623642 155877216184239254)))) (.seq (.seq (.seq (.w4 102951124225691986 16680182021424402 121953219378482990 53315407224049450) (.w4 52013026837342921 43707324824356526 75225813264958854 54116676055273274)) (.seq (.w4 363176810332622634 52998381432580426 103656632850781442 22455598729855306) (.w4 40885750144109458 53834071536903802 42011907691578522 24418463502107814))) (.seq (.seq (.w4 291088281022834770 351185245509058890 113792034244986338 137010983730750586) (.w4 16688561455308030 360647667385568978 104640772951183518 198233818407046122)) (.seq (.w4 150803455115593394 53272281206034770 77336501872561210 84655250983421066) (.seq (.w4 64954072507682602 57914737069721082 363183536247866538 39200764664981834) (.w4 290978019329770254 129841704283739398 131950678920472846 133493680519585866)))))) (.seq (.seq (.seq (.seq (.w4 189795792692910038 310265111057467702 53834153072331150 41167311005354558) (.w4 41026225582179498 342354516819772582 101966893881428882 121950427503986178)) (.seq (.w4 385835185478632938 371910510680152086 40886599458203730 161219343468925246) (.w4 363177690831199318 40886918561569879 80298371701609658 363177849756780370))) (.seq (.seq (.w4 131943678451948487 16679443487983786 39908073990721326 72974606190448234) (.w4 24425743491337098 49759036573683410 365707757257820558 84665322456026170)) (.seq (.w4 385833475836024854 371910510449593738 329260891634509906 306316378230948478) (.seq (.w4 127441968382807762 364444861006811878 46515335562862870 345310004164363402) (.w4 43842182503540838 54124724839449854 121951617442057042 216958561769951018))))) (.seq (.seq (.seq (.w4 241544437390977354 72976495979201198 149538432721816458 52429316568584510) (.w4 40886600490222746 371903462599885958 207943682042341458 259453397461702398)) (.seq (.w4 356119381215070 235528471019852326 105202799616793166 385840408102510398) (.w4 11613924561980606 182050699429350234 128564179057581742 13022914363330578))) (.seq (.seq (.w4 41448833194460114 280564832657278102 3880758606108810 363184438436888578) (.w4 290423165546441431 140392901245733806 24000803634482098 218780533907980922)) (.seq (.w4 140108007295622010 229903232081007466 166707182264320326 153338164474614050) (.seq (.w4 70487175532822 44264905823166966 42012835404514458 41589201342497958) (.w4 102952868045465090 117146898 0 0))))))))
def a0 : List (Nat × Nat) := [(2082,77077913344499867195080863),(2081,13970732166238679240641913956796684095158378116069809639374561980612853790),(2334,96718530190178667869708305),(866,918844280381440030),(2741,37222582845905589076615747165166772254),(893,22290397934546203606677664754995502869302016024641)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125795213727043061 140105211384239913 232861339347388242 153900856952426394) (.w4 71418894160158 41307717760655862 106048839386211842 218822693529921622)) (.seq (.w4 41449172678551717 363175874029749398 254137404881545383 102253638684315378) (.w4 39910251436645854 41307717797219298 111259729932920322 305892933091403294))) (.seq (.seq (.w4 150809549687950162 140220897551518694 235950675179280234 22171379365255702) (.w4 24424514892137050 134624004088463570 202453104289712622 218787599136528170)) (.seq (.w4 351858773656058 234684325264556930 150803455175236174 32726141249196042) (.w4 71425372737045458 221029486073547466 70487175531610 77341578602684918)))) (.seq (.seq (.seq (.w4 152358778690536586 371910510680152086 114747412151216210 102247432504678234) (.w4 4435526843961786 53841424407396518 152358778691060890 305190770454365458)) (.seq (.w4 37757705311821606 235912863148999294 143911316735459958 140247988986909538) (.w4 140387871667594374 24425902306166270 91976056876374570 140106942120532858))) (.seq (.seq (.w4 17948902668440374 351850163929710 211881184246825802 105203869074004518) (.w4 281273184407589066 45673152619554982 111259730150361966 153056431799872166)) (.seq (.w4 30329047171928322 71534861288402 92536880923091446 42012835404514458) (.seq (.w4 40886600644887718 121953683280823430 363184438508986150 130541165258255063) (.w4 231026009627888618 95922178574714954 155874514452416186 35968905991098706)))))) (.seq (.seq (.seq (.seq (.w4 98448053085339650 152358778691060890 31454839405222478 234680726053127150) (.w4 85221224405732294 363184438282881562 140107444740065655 208653619459203842)) (.seq (.w4 153900732120764310 71418894160158 41307717790671350 81277177317099982) (.w4 106052026148783266 77339852053352602 152358778690536586 85262821367556426))) (.seq (.seq (.w4 315357872797849713 134625030825512241 334326183681264830 250448659197798958) (.w4 343754070591605226 25131926131640562 155308381882223590 27518940041777342)) (.seq (.w4 46804549989630930 41307717786340042 40886600644889046 128568345233523846) (.seq (.w4 180041033993234762 363880884389610158 277467233335844198 15979230555734954) (.w4 71419204800398 41307717786345974 13589751260325378 21895157131713102))))) (.seq (.seq (.seq (.w4 105208460200706058 363184438231376354 102246487722469479 132515424354635390) (.w4 140246455549106190 260437756721302494 118856083959388386 33295538133998902)) (.seq (.w4 282109062373774130 351850183731302 236938749301293886 85225862933711218) (.w4 343333773977521734 71466140369678 53834269035405814 152358778691060890))) (.seq (.seq (.w4 280571957731069322 363184438354061966 69737149973301623 69781959641468542) (.w4 140247035323028369 235664935190200942 132513629177577682 324474387678823294)) (.seq (.w4 155311049196116482 91270101795678190 384154671949745094 153056431799865682) (.seq (.w4 71466428076290 41449172650107382 57915540254164118 77341578524558506) (.w4 152358778690536586 218822693529914222 26248274066735257 154041890589184550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 230742194142348011 26251826029594646 22310394655739518 102247441095786682) (.w4 322933379154120434 153056427704260402 34410584343782942 53834071708205058)) (.seq (.w4 151367783729798950 92544633267494714 152358778691060890 29343777079892558) (.w4 235525077968552074 371909896426294190 140395529627009163 219907855422522038))) (.seq (.seq (.w4 39477803938553682 235525082263651186 105203868983827022 65801452617016170) (.w4 280571957731068278 34414987037584014 71430896317300738 342345201035840070)) (.seq (.w4 371909896255639786 116742096832473815 7389403422329878 337140580230998346) (.w4 342354418310651566 111642614660665578 218822959575673518 3880758716598645)))) (.seq (.seq (.seq (.w4 119380724032405506 218776573935823534 70637499389970 41307717790671350) (.w4 81277177317099982 152358778691323042 31454839405222478 153197169252440590)) (.seq (.w4 16683844786432330 253823382622899786 21891910336457382 144614931172360202) (.w4 140783615576707330 208653323154434374 198239032452655054 384154672110962178))) (.seq (.seq (.w4 305892933119837090 207377949703080370 308578718027680710 41731145843024370) (.w4 150804958408410270 342345183855446166 363325175753937130 134907772600755191)) (.seq (.w4 182891383641279370 231448909297033078 11614955346266934 384424550483823450) (.seq (.w4 280427878885826698 127159673076908482 343333799533285394 305892933113413742) (.w4 53834754413626834 42012835404514458 308572047980823718 41589201342505458)))))) (.seq (.seq (.seq (.seq (.w4 77339852053352602 152358778690536586 293089450036668746 85263083101687106) (.w4 74670147647638625 111819265330186918 71466251915546 41307717791850998)) (.seq (.w4 331835162762749442 74670147647638841 119419334514510502 231163521808400522) (.w4 104224758348843978 35959478537883930 40744750851751938 106048280990254850))) (.seq (.seq (.w4 41448541243115194 106472559561737366 119249963806435658 85226674788302986) (.w4 323914392800405514 41450156353333902 41870684915696790 207377958293276934)) (.seq (.w4 149545356232430226 40886600592199998 121953683280823430 108835149149972810) (.seq (.w4 343335959950203018 153197165001251370 118965426526162958 116745386736560322) (.w4 34410584658090002 31454839405222322 236936236852779534 305892933091396550))))) (.seq (.seq (.seq (.w4 221031546761095498 236942039455308854 234680721758028398 216852634777227278) (.w4 72979828837127245 343333400077470814 342345201035838930 243874232737009898)) (.seq (.w4 243832975193738261 54118630261331986 34410434037225906 106048281183453186) (.w4 77339852053353106 152358778690536586 165971747628853578 118999102019406682))) (.seq (.seq (.w4 258894806883437562 216852372987907042 172899326852140277 343333799533287442) (.w4 38211278238449774 40744750851751938 236932676332103170 134722076692251758)) (.seq (.w4 166003748092842802 71418914088970 155308923047584246 342345183855446166) (.seq (.w4 128957341522792682 41450156113993986 371909896460895382 117595244750347739) (.w4 3589557521098 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1805,38388006936204600723071018),(383,940873120095352194018654560315),(2240,792320013001820974314047119385),(2741,1008918480139436062),(1554,46408052099175891694568235751078448913279595020304),(34,306288528141277957619839129536106162528273),(605,20554675179797515843647859111153823383295242084417),(2301,581893481060410418529112277022),(1644,2620643849355489561470016940277335694879760443),(259,1397804318538954781636961099731047828643309829028944879681),(1540,20828907447587900460848266661545504460011469283386),(1910,4949465078878124224908176994549806),(835,6099585964776976610520901848522711720488550428)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363183536318383253 90293360640108874 172899403150633290 268882560205399382) (.w4 323914392725423118 383303151691960978 71419183442598 40886600644895222)) (.seq (.w4 121953683280823430 371905434030377318 281407754182239223 71419018938742) (.w4 41307717741388278 231489067277428226 24143856120435553 128676626728685586))) (.seq (.seq (.w4 163476868659094894 103794583048620914 34410434156373506 105208503407935490) (.w4 134727578545365474 293132353449042058 101128443451346517 293094905597334370)) (.seq (.w4 70486990595426 41448833194467830 101968959934366870 36567646109763074) (.w4 32445555355487253 231449416031477622 71419007275286 105208503385006582)))) (.seq (.seq (.seq (.w4 116713626712482274 70486860307158 107840250048750070 103934783428171494) (.w4 85222237982495770 305892933119845918 152358778691060890 29343777079892558)) (.seq (.w4 363184176505362982 140953377203585163 41449705336934306 182231212817974422) (.w4 128986644925715465 163188392896040038 54115091446961210 278741713306583178))) (.seq (.seq (.w4 71418998492038 41449047984513526 40886600644887702 84658248866661510) (.w4 236940145279307978 235525086558749102 363184438436236206 111824015583248523)) (.seq (.w4 242427339621076018 343331703555031494 268888306614337646 40744750638896902) (.seq (.w4 371909896283956738 135048948184811895 107321829131620714 54114678831520490) (.w4 231442948027124086 41307717750295242 40744750638896902 281268485562377730)))))) (.seq (.seq (.seq (.seq (.w4 105208460200837134 231489067481899490 116745038714185665 33295343471143242) (.w4 292955035718192222 4857094809782582 224135567933508466 144751687293403830)) (.seq (.w4 305892933119845918 96336453680957550 152358778691060890 493043138890086) (.w4 353048479597382 305192454205932354 111640162234338278 158267863480213762))) (.seq (.seq (.w4 25122657443847478 41450156315316242 236936211267126422 235525086558749102) (.w4 116715503613192274 103099150296094910 153901153103454014 305892933091403294)) (.seq (.w4 342345201035838698 222904080692220138 15844085239712869 33293356215503730) (.seq (.w4 41307717790663370 105208503264945666 292991616173023714 174586329720227309) (.w4 100980739261141954 383729848071293162 82973689461280286 222860924564866446))))) (.seq (.seq (.seq (.w4 70487071326346 53834754371953142 207379186653529242 342345183855446166) (.w4 281268391010046186 363182402435488334 215683844326140234 259456996525018422)) (.seq (.w4 343329521744029186 15981102162749770 371909084706144395 43842259839526239) (.w4 336581621400931150 41166958775042186 21885579235361934 44972815184625674))) (.seq (.seq (.w4 370353975594518030 13726554735577446 363176299409647134 195001760998660879) (.w4 149823558338019794 97467043685276394 87337900238900810 40744750643087574)) (.seq (.w4 148127484285879918 235525086558756666 54541607459949486 41448618439149806) (.seq (.w4 84664901552112790 371908126757430786 15417074123515986 132934174993487615) (.w4 371197387161669542 4862880357090722 70766173820214 41448833189224950))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41026234178143382 105208460200837134 326583796353139966 342346524192082922) (.w4 45012161636929770 141091593578286781 152358284824481534 371908148090438654)) (.seq (.w4 134765218349753399 263109913483355190 342345201035840202 104080494466109674) (.w4 305892933119839206 353048559163982 371909896361411394 33295542228655415))) (.seq (.seq (.w4 107176719376124878 326584616738030846 30758204330158366 29343777088406626) (.w4 305192454207248934 383301133260234554 71419006233254 41450014463697398)) (.seq (.w4 40886600644887702 121953683280823430 305586157878848214 216496505751939106) (.w4 241721238404538098 121674621854884338 11613924533543182 15836508846754650)))) (.seq (.seq (.seq (.w4 196126123452601398 153901153083003214 305892933091403294 41307717756847570) (.w4 363176771777275394 270010718191331658 30191380597775526 88879479851516566)) (.seq (.w4 60590415957789922 305612372972085538 106186450109800930 106327320854203310) (.w4 283382163617162334 123216158686125774 123362990893501862 153197426986389838))) (.seq (.seq (.w4 343333808122958102 71466140369678 89019126460785142 152358778691060890) (.w4 371907246222151014 72694453120772178 56510669522536346 155311049218656182)) (.seq (.w4 32726068198839594 68900335661417534 40744750638896902 123219422850917890) (.seq (.w4 363325175978593646 105204517698308023 69462534279735418 216674273446268282) (.w4 99715785526939054 122944686598195994 80439942146495282 384152859445501614)))))) (.seq (.seq (.seq (.seq (.w4 153197426986389514 35959478537883930 92541519570599938 152358778691060890) (.w4 363184438511340938 65520230876357623 63972182907750226 64960828545630890)) (.seq (.w4 152358778691060890 227126205342878574 281795320088566481 342350522787760914) (.w4 384428750104662250 227083620721823650 3880758816086154 41450156280446978))) (.seq (.seq (.w4 41870684915696790 207377958293276934 149535421856023826 40886600592199998) (.w4 12319179852022918 106052859362869254 363184438294679566 16688557241702711)) (.seq (.w4 34104822741666674 106479074905233194 34411314626367766 41449172732936194) (.seq (.w4 106050347096671382 103097968345720918 360650789830593846 227088882073805058) (.w4 155310924764226914 216958561553419206 97181218156515342 77341578524034202))))) (.seq (.seq (.seq (.w4 152358778690536586 323910471577701770 235922381035088202 163895541865841322) (.w4 114915790657881110 54396690795402090 140958449713744730 3874977620239714)) (.seq (.w4 369937823253463206 41307717786345274 352511730198018 29625260642861890) (.w4 343329521698806310 371908126713518670 180074348744573535 369791064321370374))) (.seq (.seq (.w4 40463151051375066 34413496425845286 40744750851751938 42012835658926438) (.w4 281275159940629670 342345201035840070 29343777079890154 343329521698806310)) (.seq (.w4 371908126713518670 141232558792550671 107313574269750474 206818719247958346) (.seq (.w4 34415077019288026 41307717985042434 42012835658926958 236936211267126438) (.w4 105208460200837134 111643529488703970 369791266188502670 10511))))))))
def a2 : List (Nat × Nat) := [(835,4949465078878124143843383701880860),(2082,4564054729660486328554461829398586),(34,19406551288422058172463),(2391,37388756635217157333233815793758601328),(1471,10920801290146671878185),(1869,1575588019041357401228166272048157284271849128678367174686),(1644,557138912031508239605371600969),(493,12656077800010951176992880610236867008321285646771126853337118),(2301,918844286823940126),(857,37782842901499299221692458),(2599,581893481060342856288364511262),(151,21376970561586988548077265646728199331385459564574),(818,182603853519036626753898016047226533283411325815603217),(2627,822374646664749986963866094666852686373224263856479847101088852828190)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 77341578829955677 152358778690536586 50747174619162954 140957538927315626) (.w4 293132353401981806 75227118888364325 293089335034842162 281273184459237646)) (.seq (.w4 64962074346203294 41450194700405318 41026234178143382 40744750638896902) (.w4 102953194462979586 216958613031429110 166705459041904970 64110991914108418))) (.seq (.seq (.w4 80296554723092150 40744750712162130 41448541148350210 84656741333140630) (.w4 60308799186994450 140642577432651858 234968437421842350 22168884103154446)) (.seq (.w4 214977159966166946 111400467488644150 41307717790669278 21887950198744578) (.w4 493124551901194 7391885895598978 235675401922484814 144612444491550974)))) (.seq (.seq (.seq (.w4 363184438509765302 229754501651011827 371902105099507134 276204603049678271) (.w4 88878981731126218 103094992760019458 54118600276386434 221032608658557778)) (.seq (.w4 22455384109687438 3874698400697314 34974105533350138 40893575478707262) (.w4 89019534494336134 342345201035840178 107172991178312558 150809549645351458))) (.seq (.seq (.w4 234680721758028398 7391885818930870 235675401922484814 144612444491550974) (.w4 363184438189425334 94366296358682959 109570746890652430 103093524005724630)) (.seq (.w4 269307534250282086 224688626383394602 153901204632971942 34411314486382878) (.seq (.w4 305892933121278946 94506484042106678 207377966883474026 102950716163033238) (.w4 106056862343038226 305761610223913506 41589201342501054 385841709518104066)))))) (.seq (.seq (.seq (.seq (.w4 383305170341400810 224733668032850250 118994764241247697 134765218554515362) (.w4 41307717790670014 363324909698754050 351216176879010127 88885222285846538)) (.seq (.w4 11614083496743270 229902897217866586 34410434334232914 89018443797037058) (.w4 41307717789877754 102950750523819630 106048968135870822 155313149272721954))) (.seq (.seq (.w4 40744750638895294 371900039334012418 237354157651241042 30191505033468254) (.w4 103092209623040662 360650790043061242 107037875825608770 12037760533860642)) (.seq (.w4 41449172480622962 91269655011198102 234680717462929758 155311049302278478) (.w4 77341578584330430 38220675634365578 153202091186258850 152352740063252734)))) (.seq (.seq (.seq (.w4 111647029878925642 229902905750659330 236942202636927310 383303151691960638) (.w4 153056431799872166 38211278238454018 97185856686325762 77341578524034202)) (.seq (.w4 152358778690536586 365856986206244234 348723399576856658 290844287000317569) (.w4 214705662211197770 118995197896623502 13729097060128874 144612178165700834))) (.seq (.seq (.w4 52435192127754494 47922375396492794 152358778690798738 39477533571746790) (.w4 105208460200706058 125861211260135754 102257006084817358 60026087294576366)) (.seq (.w4 64954463410915394 47922375396492794 152358778690798738 235525086558751598) (.seq (.w4 206860007019711406 181202868756352101 30757852284654390 235525082263651186) (.w4 305200532918049358 383309714627960634 34414986824985254 97188570820838398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207377949703080518 342345183855446166 385834407862538474 363182973770204434) (.w4 16400896674998602 106335202207272446 166282281082361046 180777314574992242)) (.seq (.w4 107323615629872098 326591196751665702 306325676910651678 348260612349825222) (.w4 167275599662098110 45680479789582574 384146155246127462 305892933119840510))) (.seq (.seq (.w4 79589714735732758 41307717750295110 40886600644887738 121953683280823430) (.w4 363184438453676758 305758303385462943 40744750707312306 152358778690798738)) (.seq (.w4 236902488277060462 347272963119583782 11614289687028194 122934705183853402) (.w4 343333799533287410 34410434156373506 371904798300766210 291962039272515799)))) (.seq (.seq (.seq (.w4 123219427217577998 183321807982889962 65937963750853098 153056431799864742) (.w4 35963133554921730 40744750851751938 342345201035840070 371901598405693674)) (.seq (.w4 200202522937632850 123083143491944778 367821190538143262 173043971551242570) (.w4 305200532918046118 367821190470115130 305892933119841734 342345201035840070))) (.seq (.seq (.w4 123186473140031722 103935346115152366 5284388227186914 11336104487095662) (.w4 104078506024569994 64107878121547278 104218895469582850 5845306752176466)) (.seq (.w4 305892933113414122 57914827285923586 101263764679230634 116040067088189678) (.seq (.w4 41307717743747350 371909896283956738 329962744889845846 163889305575820634) (.w4 123216089820500518 343335479034449282 64959685987468242 116040067088189678)))))) (.seq (.seq (.seq (.seq (.w4 318985269054873878 342345201035840070 352511808966890 305192454205932354) (.w4 163935073071336586 253964511013309869 21889681043560674 236938749301293066)) (.seq (.w4 305198978139884966 196126784724470922 207388464046090398 46798180639246486) (.w4 41307696263922826 121953683281749506 363179709750782606 184587662525835594))) (.seq (.seq (.w4 216951011109836786 28780934837243690 15833304929206274 371902534670690982) (.w4 344597422043867863 224829600228641954 40885496717191606 342347902569612430)) (.seq (.w4 293511195305247378 263959827471469850 11051009146427622 110127567824159430) (.seq (.w4 323953597323356490 95079746351080961 72278855844932123 323911510692407834) (.w4 136592353286105814 3870339158059662 11058847150048014 121952394829562306))))) (.seq (.seq (.seq (.w4 332820059097731262 263956632241376977 149115550399800330 77341578630211890) (.w4 40744767784815306 342347022173275286 267758704698793722 383302717896593198)) (.seq (.w4 3870356337918662 358950966224552718 110138807766024506 332777976802250122) (.w4 276910205283445066 106468921707267190 106055853053651250 102111668639043774))) (.seq (.seq (.w4 264376134589157162 27514297086836806 358950966229795746 384146863573500218) (.w4 371909900550605882 332634499090261235 129831576438909366 103935341810492930)) (.seq (.w4 133493109308459906 224273243108877302 2463668413211946 363325175742923202) (.seq (.w4 33993486314481746 24984020416659634 98171473044416842 133492413317718138) (.w4 301695942 0 0 0))))))))
def a3 : List (Nat × Nat) := [(1422,21468314413920170487564854958205914553445585068056),(866,112163608444958),(2741,631411082631690495694511603759),(2694,5192928284428092165167920147038332),(2364,71031919074757130161078344),(1593,16071047998302063919589136338866747509402684076854708787208196),(241,239476909672822792747408473047620769865119328140107783),(2301,21874743620030662113842927192357769669930287197945761800530129762576013205222548635446556695350845447)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165439999502385201 98730425597236134 385838668484126350 264387069346124110) (.w4 27514297086836806 15833304929206274 121952394829565478 216951599580914922)) (.seq (.w4 385878096502663250 500636425065913 66365639364382174 281409046824035538) (.w4 41454511332592330 105205887586340846 100987667072484502 279022518461342182))) (.seq (.seq (.w4 267758704698790734 383302717896593198 3870356337918662 358950966224552718) (.w4 384146863573500218 332783938189986874 385836009973813586 201157352373168458)) (.seq (.w4 1900366503549950 24989354556850286 361207207102709830 358950966443967406) (.w4 40183802082951482 351602738135896138 176389989619796274 351638015731237086)))) (.seq (.seq (.seq (.w4 18230811298431650 26962741807483786 40187397213721562 137156978230756270) (.w4 27524334733306582 70426729841318 264375447052167130 155869948895494854)) (.seq (.w4 136588848649670994 384146335288076942 332820325377707402 87754439015080357) (.w4 202036139962739050 80297319236314626 84517622855960402 202075198695475750))) (.seq (.seq (.w4 37511447653586909 368525548034005838 98872262444522790 30470720883330210) (.w4 28641030251283242 104640004084793962 212443240820047886 27655769353686298)) (.seq (.w4 284649367988536078 103794638753825406 102953194331376470 110127593690827106) (.seq (.w4 384144209368648646 383302718111422062 41307717747939350 77339989445251214) (.w4 150810666318627978 247882971609376854 129830949357166238 177690336978082214)))))) (.seq (.seq (.seq (.seq (.w4 133491781979540190 71427279757320446 41307730623661226 11052653952312834) (.w4 16680182030077322 40463868394409018 332777976849967782 371905434028019498)) (.seq (.w4 228775347087190098 13863306182198298 27523179077507618 100839645232306438) (.w4 184549216358836310 211602007268727414 243414421906327366 235387523305113670))) (.seq (.seq (.w4 297174682125672562 102953194331374718 202029173572831586 216958535770378042) (.w4 60309250120690342 297213740823684338 385131137009393805 131945572258619634)) (.seq (.w4 118017070806795394 379219367907102418 60315082711304950 91411577928225106) (.w4 332777976849957338 384149595514933034 297213474543832122 278871399754568265)))) (.seq (.seq (.seq (.w4 260583145762915226 310265111108848570 24280483163089550 9782490508886654) (.w4 71320108204846 212036128670478 27936406503097106 371899150149425414)) (.seq (.w4 32444348539247855 260582643297357894 31174524077671382 70375187088174) (.w4 284642409890513690 11059590389236350 40465294240320466 20204974880827722))) (.seq (.seq (.w4 23294251319500446 177684680552288050 41449370108237346 41309384288309454) (.w4 91419446483689958 133491781946115198 363324909698748218 41731674013209779)) (.seq (.w4 272685341232400774 50877910069741274 293235823564491434 41167031817799970) (.seq (.w4 100845886069353170 133491339577988274 11052653952310510 91411577910529418) (.w4 332777976849957338 384149595514933034 371909896418823226 299990295384200371))))))) (.seq (.seq (.seq (.seq (.seq (.w4 3877971267223554 104640004243786914 101828785007828058 40892570514819498) (.w4 350939873006126298 11051009099762970 110133250079132002 137018542801750774)) (.seq (.w4 383302718003549362 24287372468227898 363184438509768074 97050267759388758) (.w4 131944605890978230 155867449355347102 121949370909921618 202029173572831586))) (.seq (.seq (.w4 347277228009925286 136592353314541366 332782860167359118 59324662410750282) (.w4 251996050003004026 184580688477358806 104640004194772734 257627765791727858)) (.seq (.w4 155305577249573610 94512299427566326 303643048901544362 358671716054795402) (.w4 136878977893345014 155867509489599618 84516003639525690 384149139906955814)))) (.seq (.seq (.seq (.w4 98732109362170938 347271588843427202 136592353314541366 332782860167359118) (.w4 202074936702478666 72271700395500281 98733513631144038 91418067683839798)) (.seq (.w4 136592353268664674 371909896451992206 214976941024911615 155023544091213830) (.w4 232998400383852186 258892019376134862 71367359669258 273532304697136090))) (.seq (.seq (.w4 39900196808628318 107171934894492642 219526385266655950 65374884917225697) (.w4 93102399136801698 137010988240934254 155869948873480286 107174739253726038)) (.seq (.w4 384146696331789006 65937353772960710 136592353215718642 363177261344828046) (.seq (.w4 277753912788232522 136867913965704038 328696366284082998 171636275846911722) (.w4 63122745740956970 41307696263922826 193025539362072066 136728482204158442)))))) (.seq (.seq (.seq (.seq (.w4 11059590306532242 297167977704787002 91272863613652362 371908968485296150) (.w4 22459416036485202 171919725303006326 366833944971906210 136871775361243030)) (.seq (.w4 99581116761572786 106893032284816522 375840723263755438 102111668639049218) (.w4 40185155006434278 383302717879421830 16684300952602650 384151240240333114))) (.seq (.seq (.w4 297170567587763566 252101711817681226 142637446749552694 25262716409814726) (.w4 252177744249160154 277190177749795597 492887460512058 175858714040277938)) (.seq (.w4 71367356127518 252135567768099474 101825104266070946 186273541269563534) (.seq (.w4 118015292568438810 11054513673149970 121949804706342130 16680641611632830) (.w4 297173097247345722 363184176505367206 344597422043862191 375702687481269410))))) (.seq (.seq (.seq (.w4 103935341782436738 16682849369660750 365330684894055482 29070750503609569) (.w4 137019092527153154 207381428864879522 40885496735664278 41307696263529626)) (.seq (.w4 102111668639049218 110127422149955370 150803940385426406 384152043469079670) (.w4 363184438325481170 96763352036845711 379077672651262102 89440879404459574))) (.seq (.seq (.w4 365292485636198198 16678618756746962 216950074642601326 110127422149955370) (.w4 121958102506874098 193067999440743078 41880692146375249 368215744623747558)) (.seq (.w4 41449172518773890 311950340495968710 80302026656384686 371909896287357462) (.seq (.w4 113795787841112599 16682849432044150 1733564037401478 100985369156976838) (.w4 1794405124214758 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1235,21103786610313497238283620247367049233),(2364,7527172397666147090504),(1672,1550071951258834331731400804622515067957805087),(1851,21376937110456229764949259797923718379129826172945),(2111,7527172381172264714312),(1559,172884213855163221223934117059323431739409),(1608,314474553079638002555704180768),(1791,23097912572582415772897797317586984964),(1371,8670888558928299933768),(2628,8892384609549759668362),(645,2832522711299583855092264682539847506849235006),(2218,159218636852337362950452861471946279810090497328487592986264469521),(12,3194107584187349782182942004988454933081250191346571116557)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27515022936183573 106893161222709930 118012565486640146 332492653646649634) (.w4 136726979144651090 297170477303400982 102116745272435954 110138807848340874)) (.seq (.w4 216956156372259018 41307717790668142 363184176505366018 68470233447309995) (.w4 118011547579256426 261568677416338066 371900915380982746 131941990203686963))) (.seq (.seq (.w4 70724399750908790 72129498418452762 106891271541296410 240320748401136518) (.w4 283946333295809286 38352020213800646 19211541215386874 211121265508362)) (.seq (.w4 27937248310394882 137007998626628370 312230191748686082 40886166726576842) (.w4 151227050573497498 305331241597733806 332492653713236594 136726979144651090)))) (.seq (.seq (.seq (.w4 107172368508979734 383302718111424766 104222730932783958 363184438254578342) (.w4 71208681382571 55102903769697442 104783911338843134 170789681903375374)) (.seq (.w4 62840884203031218 314346476736414874 72983479560111506 226379851477222618) (.w4 156012262614834706 136726979144646970 107172368508979734 102116745272434942))) (.seq (.seq (.w4 384146155091201418 312227954242948154 363324909698753778 292252379192269619) (.w4 363500831559191526 131943119912504797 40886342963103642 303931855454800318)) (.seq (.w4 363184438272926954 131946311039485851 40886158279512870 151227050820444902) (.seq (.w4 23013742710425498 332495496829272830 371901018699010386 236378749234686034) (.w4 25265649787674310 40886157254558522 165439999473164550 145033179617763774)))))) (.seq (.seq (.seq (.seq (.w4 70383780306630 72280015387427610 133497842427563830 16686920811092786) (.w4 193024237808066114 332782860139430606 384146154991714618 121952149860716882)) (.seq (.w4 363184176515977002 44695535392500042 66782959817270786 90989365424494578) (.w4 60312668085790802 127441822279599950 118011856777190822 166002987860297258))) (.seq (.seq (.w4 137009209819858742 342354186107290758 80434564937624230 373028885586970978) (.w4 216958535770377274 127412768203941970 137015708377487154 65236565441056910)) (.seq (.w4 51160441716153498 118009640301954218 55241888762366170 44690133466155866) (.w4 100839739755530414 90998170159883506 121952150016430270 84516222644194110)))) (.seq (.seq (.seq (.w4 371910510449596438 231733548832630866 342345304383366114 156014087971473934) (.w4 129805206454077678 22449847870760374 177968642239309098 82968823421539310)) (.seq (.w4 298435181991236646 121952923062963482 149113948115241790 347273933705126514) (.w4 373034769679067814 216958535770377274 41449047975331282 40744750643086486))) (.seq (.seq (.w4 179556934278784514 16404853380815765 131951464953744862 133490218544733634) (.w4 65797565573434650 179513808207814934 40464607124327818 136738193373859638)) (.seq (.w4 136589093608170646 64951779154668174 371909260525372570 174414412087109718) (.seq (.w4 105064346968195710 181487908624076498 10910756783595810 179513786700857618) (.w4 40463456027609522 347271013217272986 384146155207991922 136729049139973514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136589093608170646 363184438354061966 493464074884079 15983920534068510) (.w4 181527525095058062 55243490960805145 91410835075963394 181484880604759886)) (.seq (.w4 101264344606124710 373034769679059182 179512030406315818 363184438254573590) (.w4 333064356609827099 298156443111589558 136729560279755430 383302718148912278))) (.seq (.seq (.w4 110132562909403158 136841123353667914 288166469223654570 6263499291561638) (.w4 104219222138101186 80434564919136590 15977426540106734 373034769679060518)) (.seq (.w4 216958535770377274 280948451647498918 98729802706527350 40891315558000726) (.w4 133498434883225606 118019969756103810 298156550323381366 136589454240066214)))) (.seq (.seq (.seq (.w4 43569636551109262 371909896244630510 166002863336497435 162485606242820518) (.w4 168255479323632782 332495406511753854 113786553582159062 84517927812006198)) (.seq (.w4 22448864426003330 328415110482169554 15977426527391002 298155489665158694) (.w4 136728924656309230 136589093608170646 371910536294247054 35681846646253650))) (.seq (.seq (.w4 176841518352767790 177126317647663130 32159566241268798 106328037915165534) (.w4 351497492837239774 314340390802368870 247215446410201294 15975068760869694)) (.seq (.w4 133490193042968102 328415110265511506 179514387996282138 105633541803944614) (.seq (.w4 373033811869241966 136589093335664994 371910510524436818 28929741293070418) (.w4 166000720310370318 328411416683545726 10635204570713638 136731948445666138)))))) (.seq (.seq (.seq (.seq (.w4 156019229302531222 110129539306163594 371910510449596438 294786245718288466) (.w4 371899584022643326 174733604407257631 171632968500314774 379361973916206778)) (.seq (.w4 89301172642843538 41307717748983554 136869245462451498 77339989486801054) (.w4 150810666318627978 117977760133622090 149395964192826542 99998166699151678))) (.seq (.seq (.w4 370070473357200362 342345183856109098 371902985680128854 212170530936825938) (.w4 203869936595566594 107032077789634986 373028898354960406 371902075364380042)) (.seq (.w4 55247226541549650 101263666197369658 89300691645171950 102247195454580818) (.seq (.w4 366554969912189354 184017373573745590 79308510618911938 365426136242652586) (.w4 43560105997174006 90285824075828018 102116771042363242 110129539306163594))))) (.seq (.seq (.seq (.w4 137160379872909334 363184438250776938 222443750151983255 60313163060547238) (.w4 133490884303325730 101974474605661734 80434564937624230 383302718003547194)) (.seq (.w4 46799774333341498 57914737069721398 363184438190998698 41730351379679407) (.w4 51063607382836382 60313162982952613 133490884303325730 137019526593711654))) (.seq (.seq (.w4 149112925948020910 40886222566658366 342345201035183258 383302717896595478) (.w4 121949804709088062 40183802166972606 384154358404419734 113755626893027658)) (.seq (.w4 104217529963715394 276028893019318602 113787954036016306 133465339196672830) (.seq (.w4 40887841949428150 131948544366421746 127440581328175662 168114093179866590) (.w4 359944607048210670 383302717898563698 168147340539265742 0))))))))
def a5 : List (Nat × Nat) := [(12,3310429842988755146751635264318659025874513840434539921425),(486,16070815030543414712758404734790845473597684146246212548722720),(1969,1272641050697449930706131345425),(782,918844284810674248),(1289,326691843723640489857184117879864094351376),(2650,1148530068587921480),(1061,8670888558926152450120),(362,8301994186761884016778),(1059,71031919074737334522544160),(1744,3310346030985065330939365470955673495293542922193398603808),(2564,2509111538480534883006713718020381518932279320),(1194,57450220109313365242741933965140598636290509536343098650189132698875947384842)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373028898487996565 60729555611626150 110133705469002998 252382632743610698) (.w4 360925641849897946 103656972176136550 211746404084029074 145734603382007194)) (.seq (.w4 22316957166019750 136588848544680786 133490871451069070 379502526504312950) (.w4 40183802181780174 137160405654637510 149114729764956522 363320447037935414))) (.seq (.seq (.w4 249708040644274506 127442346333505058 80436605061114402 383302718003547194) (.w4 106471146312237774 373028898470560886 168157464001850022 40748242413357205)) (.seq (.w4 228735161267717546 241012972631032218 15978431684222998 355017802680303822) (.w4 324619205411805902 71247097037886 292242513678376542 106046468516678626)))) (.seq (.seq (.seq (.w4 373028898470560886 51025674037168946 136589093401201946 168111254205573774) (.w4 363320446994950822 127411445345888586 289430826306837434 168114050144079130)) (.seq (.w4 106050256682681462 136592353243498734 373028898354965134 363184438509768074) (.w4 334182456843341975 371905665804340702 275915852565357851 23302252748416058))) (.seq (.seq (.w4 281408784863005978 41450465326337846 41316943634566062 66790386021507558) (.w4 149397016534518842 136597116387394254 216950559984003726 363184438509767570)) (.seq (.w4 298997990411767603 25265495465722034 98171889903053130 101973435095785594) (.seq (.w4 383302717876407126 110128448330731670 224550474548322010 137149453386065910) (.w4 216955756912912746 292287928731249318 118016718703761381 371909896183678166)))))) (.seq (.seq (.seq (.seq (.w4 304629504340305867 272399614216048338 137010987981808382 384147151655346290) (.w4 102111668639174990 373036410356436362 110131257260970134 281373601862068554)) (.seq (.w4 342353258394356362 10629282034681054 136728507983793970 136588848649669522) (.w4 137149453451471502 149404567115999594 131910384941869138 103656972012160606))) (.seq (.seq (.w4 104222572114551022 275923427696290122 310680202541074966 127441869543507626) (.w4 101270786933464590 40184274538138682 384154358404419374 216956156372259014)) (.seq (.w4 40744750622249110 363325175735330306 37094422717900882 80434564942734382) (.w4 383302718003547194 136737853875749582 133489699188834938 37130862343163274)))) (.seq (.seq (.seq (.w4 103656972010587789 371901993599441134 248472038061673951 102951480745460494) (.w4 6270980940039198 133497446972857794 102114529069703426 110130175223992106)) (.seq (.w4 156017652815692494 373028898458764406 151091162102835878 149399464865632462) (.w4 59462849441630922 371909260524848266 297418109326272598 292107462716753946))) (.seq (.seq (.w4 43841413474623766 52426572126424346 84091914218964274 342353408964101270) (.w4 216950199186557842 106472469405568810 373028898458764406 371909896480434854)) (.seq (.w4 40886158347112647 103655249947723446 26954400874827474 71208576817190) (.seq (.w4 104219999500566982 121949804808573266 137152855000420502 110128414288193898) (.w4 363184176299712626 241298775933036874 37232704305306082 22311339478549350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 266348941684581534 267055931954762522 113787562901309234 312095248167011474) (.w4 292244536399693486 136588187117752658 149396565501880974 373028898458764406)) (.seq (.w4 151083057442138790 363184438254573590 88034195970498675 72981662976381350) (.w4 127443334193683850 273102781989457618 43567171255478218 216951599628751046))) (.seq (.seq (.w4 101272320342297994 106472469395999802 151128227910848302 357686553855198949) (.w4 63123729258978234 151227050513733826 305331241638103350 332494771132113522)) (.seq (.w4 363184176199831890 268317011846145259 71247097044106 106479607318387838) (.w4 310302326933357686 158965679687796177 266066448959349158 103094284285710134)))) (.seq (.seq (.seq (.w4 312096317816507942 10629281741743338 106469136294677338 137149453488033582) (.w4 110130174941931882 384146155246128938 363176810492137810 156995379585722698)) (.seq (.w4 74523740732983066 33428475946668466 90989713453941886 268457469959021922) (.w4 109847458921647206 153899624296811610 64951401021116702 41307717783063242))) (.seq (.seq (.w4 40744750638896902 352876802418178 221872768861406078 8799814969133906) (.w4 343335723819794434 236936236852779534 363184438279211974 24986236506506179)) (.seq (.w4 128566970655773454 343757614054969238 208927260394457578 134619683308250066) (.seq (.w4 63122006958476178 41307717786339126 371901589815764482 222301383821994066) (.w4 208932998542069322 140811969630640338 84523107602731510 27522079696423150)))))) (.seq (.seq (.seq (.seq (.w4 87329593687475106 152358778691060890 155871370695746046 10626640296345882) (.w4 70637274601634 144614931462824438 107174833861103874 268643768694548810)) (.seq (.w4 140389568108763461 104220218563827506 342345201035839286 126705709204711754) (.w4 124343420217266822 363184438270430798 60312389868097055 211461222332698142))) (.seq (.seq (.w4 223566596325186010 106192802283455126 84523107602474314 268600745875933422) (.w4 154040361785166822 34411314508402974 63122006958474238 41307717781489462)) (.seq (.w4 305761537295197698 101971081474543806 70637293218470 234690239607284214) (.seq (.w4 106052928195858446 363324909383913258 268461042444118346 152352439543604178) (.w4 101971081469829618 343338437954306298 236936236852779534 322686959936146374))))) (.seq (.seq (.seq (.w4 190633238248888237 66782693529294570 154182619584991142 305892933121287710) (.w4 41450014299587722 150804868393665686 371909896240831054 134767438842468527)) (.seq (.w4 16967153725188426 190632203021257574 90285824256841450 25271091529451370) (.w4 335738351721713570 17245021785495726 41450014352147214 40886600644887702))) (.seq (.seq (.w4 150804868393665670 31454839394074826 384003205493227666 101971081339273326) (.w4 343338437954306298 236936236852779534 371909900511939526 58202846865631314)) (.seq (.w4 91278983770474270 129129886160848718 227645969358849722 23298876916043522) (.seq (.w4 34411155666050510 41449172491634434 41870684887385238 101971081471272450) (.w4 343338437954306298 268496618616461838 0 0))))))))
def a6 : List (Nat × Nat) := [(362,564568667518659117116004901002),(2124,23097912602291163585298956546235162653),(645,1429008825375121092513596392367840724618001840437883097953658762158109),(887,21293890854345576353583273448042929170800261275285474796601376),(2204,23203657943012944886666520805810157204736439607312),(970,112163608445000),(240,8670888558928299933725),(996,16070943763909926419695032535520722956220047004542178351644703),(1908,9408897935667911835677),(2292,42207755787087644144964889756813221917),(2385,7849849652200313149579677748035642),(1579,2832514543027031166509394283430766712929378333),(1907,12756511427777138069177496430513234027534475839207716331708445)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363176325208808013 234259852793719114 103092995562735386 243975245985024826) (.w4 104220235466740530 75929857127156566 152358778691060890 106478387734184138)) (.seq (.w4 305892933118269226 363325175978593222 132794524121602259 351358288676722866) (.w4 143344278158379554 223144792038378298 25267655754318694 223563349512753074))) (.seq (.seq (.w4 222298112250025770 33855563195025646 383301661249444002 4437901794683558) (.w4 32722305716912294 46804549989630930 41307717790664502 207377966883473006)) (.seq (.w4 342345183855446166 305761537292701930 7113863999197374 9932470615349838) (.w4 633475493199882 144611005761520518 363184438279213314 24284588185593942)))) (.seq (.seq (.seq (.w4 366414335259774706 128566421039813738 209634044575943478 111253321906591882) (.w4 3880758645821730 97181162287071234 42012835404514458 41589201342497958)) (.seq (.w4 371902049378706946 247631902713161810 130678806216509522 125893190430693150) (.w4 103090706504550066 182048917001277002 118997843529504582 154321772125562210))) (.seq (.seq (.w4 343333808122958102 71466113761390 41450194709062134 107176199724795030) (.w4 342350522540427802 363324909698748650 20055691458288051 102247466967043058)) (.seq (.w4 22448757061255782 104219462587056818 41307717747936086 257385031381362178) (.seq (.w4 291965887631917205 98871369175996250 265365471454103070 60590415839957350) (.w4 40472024537439378 231449575011719242 144755252098312878 153338164474614050)))))) (.seq (.seq (.seq (.seq (.w4 3874986209906966 34411155574423678 97188570820838398 41307717783062962) (.w4 308568221010954702 41731145781420530 149678968486823070 343336333426888858)) (.seq (.w4 5137878250488430 493124552163346 144611005761520514 371901589775126786) (.w4 22453965749069906 343755599637716014 140104910601790834 152358778972344210))) (.seq (.seq (.w4 305892933113414122 21891910157148658 106052859363000330 363316916560924686) (.w4 218041835181386058 128566841771885826 24284602147474790 305892933113423390)) (.seq (.w4 342345201035839286 371900047880818922 66225485921819359 313776431548275110) (.w4 106193820285732538 71418901374046 41449370075341302 40744750619886742)))) (.seq (.seq (.seq (.w4 106050299675092482 363184176199830502 95079642325559626 132508625526525846) (.w4 102247458286802718 5843721876219054 41589201551687682 150809549874337930)) (.seq (.w4 40886600644890958 371903462599885958 20618202162243666 55529849170630058) (.w4 265364170298035034 140247361920501162 144751622872045706 154182619469517090))) (.seq (.seq (.w4 71466113761406 41307717781496310 40744750638896902 41589201342505538) (.w4 149538149217150466 155871370695746046 25269823551285578 111261593817128838)) (.seq (.w4 343336333426888722 291963910978906442 103096508963557294 80293492411403062) (.seq (.w4 119420060474479130 153901153252609130 3880758646083866 92544233705112574) (.w4 152358778691060890 221877218377273534 216950560016108486 363325175997344422))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103521142847154258 344596674610798310 107604498187357162 9640850822600194) (.w4 144470148099935066 342345192445642066 150809549874335978 343336333426889038)) (.seq (.w4 234680721758028898 149683735724363790 121953202024421538 371910510680152086) (.w4 107595491513771083 103099093472880970 4577312313121282 153059464080198458))) (.seq (.seq (.w4 342345201035839286 9932470508392682 493661422813194 153197169372234626) (.w4 108867677848797902 200204582269954378 60590810993198158 25263313532557686)) (.seq (.w4 107878697415545466 102115023070102654 153056427514073322 34411155572592918) (.w4 305761537438187522 236931778687209662 353048479606302 31595581184738174)))) (.seq (.seq (.seq (.w4 308571618425641486 136588968913342622 383310272851021194 331613251662588234) (.w4 119420060541716970 342345201035840202 331694425470734570 283941282536557589)) (.seq (.w4 7111660801694486 244014970206886478 198232151907961957 25269824580813114) (.w4 40886600644895954 150804868393665670 371902049376215618 200204581222130899))) (.seq (.seq (.w4 108863709412135122 172896938637339066 107881961455026894 308567486841297062) (.w4 343333799533284182 71418889306222 41307717790671350 81277177317099982)) (.seq (.w4 77341578524296354 152358778690536586 305761537292573262 353048604381374) (.seq (.w4 144611005761520510 136592503604187394 383310272851021194 234261592144718154) (.w4 45108373000095410 383447999472146614 30620486248236566 102113657174426318)))))) (.seq (.seq (.seq (.seq (.w4 41449172486784162 7111892782875798 371909290650442318 216674083488114770) (.w4 119278657290968806 343762609116613610 118995584450497002 71466250866698)) (.seq (.w4 41307717786345974 153197169372243458 25264834053341386 330382810950992742) (.w4 152353088105685502 149677435003932862 221884348093372438 136588968927366538))) (.seq (.seq (.w4 210308287003437386 222439034182107266 234259505834305038 45108373000095410) (.w4 119427052647025910 149543663888172458 305761537359941790 155878491823739070)) (.seq (.w4 4436952567451986 305892933119836326 41449172491638806 41870684887385238) (.w4 371902981386610178 324193087723120722 61998971824702130 100983071443587954)))) (.seq (.seq (.seq (.w4 209634044597308722 154322051163561922 41449116933230870 371903462599885974) (.w4 109813821873006674 103096569073571622 336717849098912894 34420793575417486)) (.seq (.w4 21891910278645506 105208460200706058 70487213416930 44265051946820086) (.w4 152358778691060890 261674906157656394 297312997283662706 111816705653673010))) (.seq (.seq (.w4 384002561402806210 27514297404820306 97181162287071234 342345201035838698) (.w4 21891910278648042 105208460200706058 44308207969313250 103090951265259253)) (.seq (.w4 163044665969020490 283943219448976438 102115323621867834 343333799533285394) (.seq (.w4 63130098638848110 152358778691060890 324163897175648586 199358004581302962) (.w4 222021013695433750 347276334775739746 10276926720998 0))))))))
def a7 : List (Nat × Nat) := [(1071,129206308110414),(790,3501587262601287454804699445399534107753979935),(314,40546200512422775730951640316123537437),(2392,30214629967569511298701852962539147558560389136505681866373556762619634454751533851559647309470072843)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71434753056384353 152358778691060890 9922892725158318 29343777079888986) (.w4 305192454207248934 3878864562753742 363184438436888578 140959884029633891)) (.seq (.w4 111816271860012086 206957789224216906 359097115440384882 280701936297121694) (.w4 144471449266495178 40886055030564382 236936211267126406 235525086558749102))) (.seq (.seq (.w4 134729425381294798 103098798161602834 154325053487254326 70487175532822) (.w4 41307717758951926 371907396612990466 369931809326606418 314486381064162398)) (.seq (.w4 342345218216233422 250028731696353514 235525082263650926 105208503442801358) (.w4 109115202500633058 178113240909291626 109848141619332502 11051176438860894)))) (.seq (.seq (.seq (.w4 250028611391521078 52425811920097562 342345201035839922 336717853265168726) (.w4 29343777079888986 305192454207248934 3878864562753742 153906921374154754)) (.seq (.w4 250066682028298530 103101916250444193 209633464725998390 3880758645821730) (.w4 41449116898361346 281268520099054742 363182402435488294 111395949237933895))) (.seq (.seq (.w4 371909896242531430 111394059383376991 111263260358286274 235525082263650926) (.w4 151372482460719694 70487117729994 154323352848114166 22173354087780586)) (.seq (.w4 6978211626686478 99576267796974690 208366711598685202 181200519232818278) (.seq (.w4 25270009375949942 111254335625694314 343333808122827042 71466140369006) (.w4 41307717790671350 151367783810409986 352511808970554 29625260642861890)))))) (.seq (.seq (.seq (.seq (.w4 371908126713518630 26675278548674642 22313255095572258 128570071616914098) (.w4 237927901916237710 27524656643248026 64959685987468242 342345201035840070)) (.seq (.w4 21884982455111914 10632868025925642 268144389625817418 13589394894691738) (.w4 128566970619207466 318992007991074498 104220385842104170 71294444440406))) (.seq (.seq (.w4 41307717786345974 29484518856923726 10628792168946214 140527153389174958) (.w4 40886600644889690 105205922166539398 363184438413959650 140387652692379891)) (.seq (.w4 80575461462713706 343333391576403698 63130098638848978 151367783706985626) (.seq (.w4 352511808970554 305192454205932354 40886600644889690 363177738321855622) (.w4 53976933977663818 32443914712586034 140108454120326270 34420793816721598))))) (.seq (.seq (.seq (.w4 64959685987468350 342345201035840070 236940145279176938 235525086558749102) (.w4 371902208434834350 318990104412530770 41307717786339178 140354385126958594)) (.seq (.w4 140114454125682042 43850927012646470 30333217462750514 63130098638848978) (.w4 236940145176806554 207380084547455918 342345183855446166 140572650004353258))) (.seq (.seq (.w4 134724588924380157 363184266473183026 318985817813264714 41307717786340950) (.w4 324157922884265474 366273241323471538 92536880852313742 371909260525372570)) (.seq (.w4 45952080841183143 87336199427401350 81840664140776602 42011907691054218) (.seq (.w4 371903333750867110 208224576977086546 124633115696631454 305892933093234482) (.w4 41307717760648498 45108819733587458 132901444342327626 126039524204028142))))))) (.seq (.seq (.seq (.seq (.seq (.w4 148127583338303234 236517370131581874 118855954994894626 107035848536425370) (.w4 154182615182675982 38211278233609758 41449172732936194 10630329991758998)) (.seq (.w4 9331077708065098 24277897708507114 6122405108452182 347276128521457643) (.w4 342345201035839286 281802235303242058 268889569460560130 140955812528721898))) (.seq (.seq (.w4 8806570816509886 97188570820838238 236940145176806554 21884982261907470) (.w4 105208460200706058 40886600644889690 84095298913240198 371909896426295194)) (.seq (.w4 39907550020934251 10628792394384022 268148572924084942 100987714219875822) (.w4 140819146540785114 277612832909107458 30329768422739986 41450156280446978)))) (.seq (.seq (.seq (.w4 281268520099054742 101261522667766190 224124637046836314 352511808972318) (.w4 305192454205932354 266461496885193034 220756893269426762 124629834240171426)) (.seq (.w4 153197426986389514 41448618540863770 35259390453941398 10632868025794566) (.w4 103934889660098890 60029591870835510 45108372930364394 383725742209439958))) (.seq (.seq (.w4 172897230688296346 224134695949507634 10625867423482574 8796271583103826) (.w4 35959495606207326 41449116898361346 281268489856287894 353048479603278)) (.seq (.w4 305192454205932354 207380084394100974 342345183855446166 371909896480428266) (.seq (.w4 119002460734525647 135152088817936466 371909896253283698 13587779942124867) (.w4 25265941946113834 369931539815269598 343762441540406594 144757421178947434)))))) (.seq (.seq (.seq (.seq (.w4 35968905990312194 52426640990076930 77336510462757446 152358778690536586) (.w4 15129660323471162 105208460200837134 215726468786102754 80441771830617437)) (.seq (.w4 298015262227016010 103944533162140522 103797525075405462 92536326990010354) (.w4 342345201035839170 21891910278648042 105208460200706058 363324909698752994))) (.seq (.seq (.w4 329960379440076787 37791187481465250 103090710778023234 163467827558026546) (.w4 34420793575281694 63130098638849086 77336510462756306 152358778690536586)) (.seq (.w4 129096451210422602 298021125737745142 41448618711516706 371901267871597718) (.seq (.w4 70026775735281746 119137717827602702 266489593397839070 26536217215572502) (.w4 21184163851469550 144470199341623958 343333808122957838 342345201035839234))))) (.seq (.seq (.seq (.w4 29343777079890154 235525090853847550 363184438248014542 117595266471461615) (.w4 159244968574911214 40181555952293666 106475535807482094 140531001557456882)) (.seq (.w4 352305450257498 235525086585618446 305198840700934734 88319102717730618) (.w4 40885522458544278 34411383235740826 41307696264315742 343338438273073154))) (.seq (.seq (.w4 136590381894275358 216951595121315210 371909896499833486 128434737202370583) (.w4 310405135860435294 383302803798043302 216951582194601378 349067878494447946)) (.seq (.w4 314769187521365130 90144949101595198 156293746229717306 139656568905468394) (.seq (.w4 132367711732571786 234263856815214822 65375035419855286 77195768678909090) (.w4 65410567445088842 0 0 0))))))))
def a8 : List (Nat × Nat) := [(844,94905289007687715818561547),(1018,5801472324999843091864818186166283),(1972,53175285998390698066710180381637976080),(2075,8356947035933503143239441063559196),(1541,13691846734),(866,596748759465637497290927357981),(2280,77077913389545758871773296),(464,38349386413389357179593798391553320164176717991981478600359145120680153350177239891080977229757546525)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45252769776477029 166566736710403922 23295775968533254 266771094041334102) (.w4 384150703358282838 139551014507579882 155456253361720738 121995301541451798)) (.seq (.w4 84373389218223149 156158691127264406 267758703432798554 27936406474654518) (.w4 104368544973656702 384150703363005854 234304083392663874 185712807528440453))) (.seq (.seq (.w4 288415991017835282 234263431345930242 317578061646201546 139967153888757570) (.w4 104361613011657634 111115994772475770 155456279237561286 121995567821428758)) (.seq (.w4 374438558137647885 155456279237558958 114606928073922582 261853425398515210) (.w4 279575091833540334 139408623423655490 16685121278126734 310400802270413462)))) (.seq (.seq (.seq (.w4 342345201035838970 216951582194597934 33433160637589834 36099167911084990) (.w4 239194156996953086 139689441316114470 75233587361553430 142923285519469422)) (.seq (.w4 253265251503116390 23295445215022034 139404753639910054 105206016451357326) (.w4 42153233754038902 88314034554473198 371909260525896874 54396497730506719))) (.seq (.seq (.w4 252979898092948666 26817125205610162 278871335349198090 41448438100332510) (.w4 41307696323300002 266771089919648374 16685121258720198 384143685386440074)) (.seq (.w4 383302803831196010 371905433815813538 20625762377830367 54396304223963886) (.seq (.w4 384152421482170626 216951582220945770 37341754909076110 177125540280860682) (.w4 145171584710021078 105208512071532546 134476209958627458 106049445083155350)))))) (.seq (.seq (.seq (.seq (.w4 23295320881302354 216951582221478566 296749256218356042 41450688663192138) (.w4 309559830211790346 155448810132548262 296791528377358358 65520905336983025)) (.seq (.w4 177128748545016406 293934614653378326 2603920586376254 288730196529053698) (.w4 296748204732385458 24140398452738590 217373090521360738 242568489423274746))) (.seq (.seq (.w4 139967793802577598 122801599797726098 16685121258720198 216951582194601354) (.w4 371910536113884130 249319957931731026 309277762471134730 27658131380699142)) (.seq (.w4 266771094093241666 253260222356197242 105212995674378562 212067560232526454) (.w4 20058590392163409 383302804058606466 371905433815813754 247769523166026227)))) (.seq (.seq (.seq (.w4 26813740771645322 23296798350049754 216954979768011666 233695417773140298) (.w4 128425228288069242 40896019359270270 342353413012654430 383302803949292434)) (.seq (.w4 284360806133992866 111112756220989166 155456279098891294 293835774823307286) (.w4 49476359017142733 41448438075163974 216955516356724986 38492748032485458))) (.seq (.seq (.w4 146860619253875766 384987401680523346 232437408897374806 50455147662085810) (.w4 134483636093655814 107031570844424482 122801599797726098 106475638829419462)) (.seq (.w4 111123970283340250 142965453450056002 30469715869374877 70375446348030) (.seq (.w4 22318108237038354 71435375808545462 105205544240350362 342353413299307670) (.w4 383302803949292438 106479633289907026 371905433815814022 100981370755776559))))))) (.seq (.seq (.seq (.seq (.seq (.w4 6836830036495994 104220029634020014 253260222247668630 139973239766058758) (.w4 155448823295446906 363184811834939414 91135062457821514 6798124780947546)) (.seq (.w4 29766161506435302 152778800722414778 142639911957495826 242711245685064478) (.w4 145736879815600334 104216791228678830 253260222247668630 193736875849878482))) (.seq (.seq (.w4 139966019990650926 155448475403095930 309528366625921046 41451818223477798) (.w4 50456569596158146 134485779125962758 84804114457242018 383302803831202714)) (.seq (.w4 1620334524697070 216951582194600902 188914681248032850 309561483796613426) (.w4 71434920455375106 74381302407569602 386398878419060742 320673638184979310)))) (.seq (.seq (.seq (.w4 139825424134244030 384146696154189790 139408623423656034 155447946879511182) (.w4 371909896240830486 47789257264762251 114639667235196538 178807810042432386)) (.seq (.w4 156293759327472530 139409473780391326 371910510524436802 216394073061959762) (.w4 92677991910409426 147564637545505638 363174422344835910 22456625476048903))) (.seq (.seq (.w4 216954979507448486 331933404939921738 101128868511026810 11612481504480442) (.w4 28786698364722618 72127965223912206 25131827311616006 139970035801194946)) (.seq (.w4 384146155019117474 111120388312469830 100848106345663430 139411045728720258) (.seq (.w4 121960537844165262 371905433768235330 130367894674155602 348118217137788002) (.w4 101121347869677526 316589540792009874 294915408996274206 24145470792598290)))))) (.seq (.seq (.seq (.seq (.w4 266771094040674942 383302804023215618 384143483533861702 371905433815813698) (.w4 82975818864371794 377671251261595898 317716531521982190 383302804023215322)) (.seq (.w4 216950023162767834 80970767141251154 201326615910614162 294635312773933114) (.w4 346145504103836142 376975058805395322 216951582205479830 288587100108204362))) (.seq (.seq (.w4 155170049712531362 239469189528883510 71419016714910 33144445470187526) (.w4 346151993817632322 16680641869844346 216951582221478566 333731078569535574)) (.seq (.w4 371451603088245430 201334041686773982 333763057543088194 139970740152108294) (.seq (.w4 384152769154320746 54116800633966918 346145186253841222 376969110275690362) (.w4 216950023162760586 307274917544798290 87188121924864250 316032165501011406))))) (.seq (.seq (.seq (.w4 320956109312297290 54124128040584410 156152991530166746 139403667079762018) (.w4 216951582205487758 233663138051205202 261846136766667030 104076109248532206)) (.seq (.w4 86905882341350682 224408946811670758 266772678884134794 253261965834521686) (.w4 41450014342973422 40885750092466630 376966073663556030 139404229688500402))) (.seq (.seq (.w4 216950023162768014 346190386771339942 233698432724960905 294783149942311810) (.w4 156434496555123382 253265646636834206 40886055036978502 376966073663556030)) (.seq (.w4 155456253361725618 363184812016208790 227228235461798218 125611470399930946) (.seq (.w4 69042958747109334 350649112337648454 74385507174519262 65936894422355694) (.w4 346155631677343406 193728543846240582 346181612075419038 0))))))))
def a9 : List (Nat × Nat) := [(464,76473450434689251052437600),(1660,1010281181091733699292398469177),(1755,154147450979882725088288927),(1537,4888642607053496217624766611283998),(866,1058458072282415134),(2459,54960744543689870037084389366888669380325672001584754880528891733098023305606060541460509)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64958079992009129 88032563884263406 307865955236119894 121958021230035606) (.w4 155456253361720738 371910536294239126 20340399574329426 54395857783033018)) (.seq (.w4 75235245278308078 104220029340812550 279717302395408710 64958079817812318) (.w4 48064538813990394 23301449646147730 122797180453464538 16680577445334906))) (.seq (.seq (.w4 111123970492141438 363184438354055490 96064389118461271 134482661175003210) (.w4 266772180567272114 279720613613865902 88032563900652574 87751071723619654)) (.seq (.w4 294504698475127342 383302803815206282 346148111085538198 216951582194608806) (.w4 125574492136482898 26812246132589122 385552297270380042 60166657173165286)))) (.seq (.seq (.seq (.w4 226381457786998510 16678859201260250 104216821266583422 84380660620008862) (.w4 294504698689294762 104368545088736674 53834071568100006 307865942317926954)) (.seq (.w4 363184438354054538 379503110916843119 266768654375135978 294504698689298190) (.w4 41738472985529238 181766724686514634 20621433066164570 82829610479718274))) (.seq (.seq (.w4 181904863810890406 159106305740967814 307865942317926834 122805156063284618) (.w4 386582045793128770 104079846122133933 72279800912488882 20629838296981394)) (.seq (.w4 99572282071781250 321379653279221258 139825222438556722 253259290072655470) (.seq (.w4 88183540563117218 105202816664930758 159113126100931970 384146365456129806) (.w4 266771094041334102 155448303604404090 121995301541451798 281970768754445889)))))) (.seq (.seq (.seq (.seq (.w4 139971573377081974 363184438354055490 62982261910970547 60739382446326930) (.w4 104219277939770582 104368570964715994 89301172917046242 139402146577981670)) (.seq (.w4 216951582205487758 294539728544927114 130400006977038857 63121233943270158) (.w4 41447957216432002 41310372088056602 342352545679352942 23299783364905874))) (.seq (.seq (.w4 384146159420123610 89301172917047178 139402146577981670 284363816925473422) (.w4 216951582365388526 343022200924219722 46663889848961202 43569408864880026)) (.seq (.w4 134483348402670386 147565294778523826 383302803814417934 363179709537783202) (.w4 225961168548243786 134482661033451410 104076139312906938 47500412015813674)))) (.seq (.seq (.seq (.w4 41448438128248814 41307696364979450 342353413262747306 101268764127596898) (.w4 253268807768671758 121956767099585174 139552942914735522 363179709537788082)) (.seq (.w4 78321719287851338 42900832833308350 87477795980386862 41731347544606974) (.w4 46374426238452882 156153021521921262 44448945162095422 309279617957040005))) (.seq (.seq (.w4 121950698001080950 216951582220946850 128391522531224206 155456279264304466) (.w4 371902560433018902 227611426043799638 23295234992316746 104368570744250266)) (.seq (.w4 371905433919491490 199638015044133195 361908725705548734 308153881301420574) (.seq (.w4 383302803838275466 71426257728244566 41450194692934114 41870684920808598) (.w4 342345209626036486 284645674303692690 384146696184988122 155452697113332630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 361952985467131926 360226021993290993 23303098931020494 11051009083116438) (.w4 121953292135501218 371910536294240578 294075438290217007 20624920455093542)) (.seq (.w4 39196229343881546 104079291821533146 262549888714216994 98871583950570058) (.w4 95777657036932638 104361350985753142 216951582220950942 106049444845005454))) (.seq (.seq (.w4 371910536107723694 78826785450066 4574567545116926 216954979507311426) (.w4 384146721848361274 55104015022401866 344605105566977210 70725430543060658)) (.seq (.w4 319405931256944922 25269287739924370 361917955552513930 81279621244322266) (.w4 87329121268467026 41166988868257902 41589192714945706 41307696264316046)))) (.seq (.seq (.seq (.w4 342352476960923554 139403667079105426 111112584306567822 122805181905310018) (.w4 349075201413687626 149958476336400874 317012448836395534 90708130976965422)) (.seq (.w4 363177836996266750 40894069724977387 185709813972274926 104360083956501002) (.w4 264097816265428874 139552942931905366 155456253361720290 363325175978596374))) (.seq (.seq (.w4 132372659563173023 365004473546769990 277891713509428722 156573636240287734) (.w4 11056034043597150 59885813824424754 139964203412949138 102113107427530986)) (.seq (.w4 383302803800525910 384146722026885442 296650528877259082 57354505986444977) (.seq (.w4 103656993771953798 22456625460484334 11056034092093794 63544988240644914) (.w4 25272109480085158 264097816265428874 139403748642065238 43710713361934990)))))) (.seq (.seq (.seq (.seq (.w4 104361591683099098 363184438489061398 164033581295708246 125610375183271990) (.w4 114638494716069774 197667716056548894 50181910532917250 296615760856024282)) (.seq (.w4 224410196700500394 63544429887948790 60167288761026706 384147233171902018) (.w4 383302803798036578 111115513493523286 371909857689407810 293474788182796370))) (.seq (.seq (.w4 81872815849582 264386326451003722 361910198674983830 111123970228945370) (.w4 363325175842410818 162485692266817618 225958017127612990 40886420150094462)) (.seq (.w4 384145450589815962 156434488005693538 216951582216364930 162527698187783042) (.seq (.w4 265820948432887169 65515051328148313 20621875423808698 265787009533149758) (.w4 132366771192930870 242568489349356402 147708497400891934 383302803846533466))))) (.seq (.seq (.seq (.w4 361908287414537186 284645674109305494 16685533594979222 139966823403816718) (.w4 216951582370369090 299666052267452498 252979898092560030 70590903629980178)) (.seq (.w4 77196692150486918 50879288624874650 24704284953610586 284645674337765446) (.w4 139408623423652502 16681139739372174 139966823403816718 155453706435888814))) (.seq (.seq (.w4 363184438489061398 30470720872415935 142779055991358530 32439993213583374) (.w4 27655769287495750 22454508002018062 107039001101937294 106478954563567930)) (.seq (.w4 111123970228945370 24708579836236098 82971012654541130 307872702844831922) (.seq (.w4 41729930247342338 72134901368424430 134484430506107766 60166030389743578) (.w4 9151780818498 0 0 0))))))))
def a10 : List (Nat × Nat) := [(304,119087864188128607517900939),(315,1013420427748450443),(872,13690847262),(866,1085479669643984913),(2571,918813498082828366),(1594,631425591254523727444398432352),(451,918813497210306638),(1888,42374193274965087414157823302704758967),(2130,190834208500857068436940322590546737165862530062057544)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 104361351167938441 383305170372595578 299887753102436398 23303077491973089) (.w4 292664618632544258 100846551763331034 226377021065340974 16681139739369802)) (.seq (.w4 104361591510337294 361249298044885014 107172308534896637 218467432088797902) (.w4 24745963129350134 20340065369528773 63122363676691954 376977060033014438))) (.seq (.seq (.w4 363179709490204994 377500214101748042 145034412172706862 178392379452759966) (.w4 34410549988234674 237221847748378646 319407000539171634 226380354094705114)) (.seq (.w4 16686542821458622 111112584548517646 104364988840350018 7716727296301078) (.w4 41448030202954493 309560564651196418 266771089698787370 122794229546948630)))) (.seq (.seq (.seq (.w4 26916361748163238 71633637677510 36390036220086726 130393598648454086) (.w4 43708737585611410 361206683255515610 25269287739924370 361908390499000650)) (.seq (.w4 384146154992632122 216954979507441986 361952719187283362 57360484595600881) (.w4 74950432812765058 266768650309013170 84234597357915078 65795486714890038))) (.seq (.seq (.w4 333059185435412146 87335490993069086 310406978114094234 139552264307019170) (.w4 384154671939135190 216955374692010902 26783028775299402 326303846054298166)) (.seq (.w4 57354789470277106 74522460902204350 60308794987187950 23302218482517838) (.seq (.w4 93809415457414174 64952530653219566 84235645279339690 41872639132765102) (.w4 279725230982366358 104368570825778690 122805156063288734 155448827570490174)))))) (.seq (.seq (.seq (.seq (.w4 349849295188727830 20055919101680389 15414588559527546 23297051611437914) (.w4 114632125282715250 55523294969014746 280141889824163362 66782959943098142)) (.seq (.w4 156434496815827858 383302803949292438 155448827333119394 361917126487513110) (.w4 134446335488764234 199639337817022054 65241225676916506 41166997473528062))) (.seq (.seq (.w4 213429760491455802 333059185411819182 104361355541421086 361909541649058646) (.w4 224410183968427914 363184438354055490 283801970974950715 139683978143664890)) (.seq (.w4 130398632495877618 220468438797583682 147568021952596882 319123584386535770) (.w4 139975129642632738 114631369327575750 383161731374055734 139551894889376218)))) (.seq (.seq (.seq (.w4 104367892218190058 216951582448881058 268290577435797586 27944395110548278) (.w4 371906954186664590 362891946690911519 41451169757857234 328272667800702642)) (.seq (.w4 159113177642896882 87191892945864538 72137607169508654 262274048513745782) (.w4 55243383360389574 139542656721955466 139974107351161066 266771094040685222))) (.seq (.seq (.w4 383305170372595578 371909857581665698 220187298034853970 348259177742017594) (.w4 253257821434350362 77206016475471642 106048908309234842 310405135573124270)) (.seq (.w4 156153021800193806 155448810302016406 25265495515535382 66791661452207830) (.seq (.w4 282013825801463854 220328800868436593 94797390849843734 156572218935020130) (.w4 156434488005693538 66783204904210298 103656431126521902 25270107975130842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251146518385986354 266771656799102678 155456279121300374 156475986188507158) (.w4 114633736086556545 46798039027097434 15414588378907802 156148954381232118)) (.seq (.w4 383302803949292438 122804133754768358 281968887274482342 216951582210730030) (.w4 193408965083212106 30330094949439366 72570036358062 316598689040769630))) (.seq (.seq (.w4 41169978157631742 46656330751347482 55244483124731678 139403667079244250) (.w4 107042557439709506 281968887274481366 155772298746734638 318847293258794301)) (.seq (.w4 216955443411747254 255060119650904110 114633847560541018 181633181278080498) (.w4 383302803949292434 101966124983190854 325740836017341078 122804133754772510)))) (.seq (.seq (.seq (.w4 101269227968604838 361913072142584726 248448305269647442 23301995374124706) (.w4 101268764079365150 349803798353618990 281971816737738146 363325175842410818)) (.seq (.w4 43841413612349867 40885496994671066 104367295161369742 383305170372595578) (.w4 363184133323688790 50877909021862218 42997770451362398 103094129416013042))) (.seq (.seq (.w4 251155989021396718 147711722844266802 25265469637200790 139552942931912406) (.w4 43564873482837838 363184438489062482 114632129845699627 47924230929322338)) (.seq (.w4 125613557860337026 41167139277965146 72129292371960598 156151514236784366) (.seq (.w4 383302803752292678 383161731219922206 255089882665658842 361909541797302142) (.w4 266771656862270158 371905433815820966 20337388829386834 66220821878997302)))))) (.seq (.seq (.seq (.seq (.w4 316027286423278122 262268413688875010 55243383352009330 43568193698867850) (.w4 25270984256724050 361909541860477926 156152991774346130 155448810302016406)) (.seq (.w4 371902560694900758 371340717749413970 314760666334431818 139826953233965998) (.w4 216951582220953646 314805660588255886 81003819991638621 174165461524089282))) (.seq (.seq (.w4 264097618607540050 99716257953819302 155448810390622086 371909896499042326) (.w4 20055918044096598 227505321881176922 95350977678743854 342353387204970174)) (.seq (.w4 96907422368342574 62982708284295422 92403650873853482 264097287974356842) (.seq (.w4 89729754651230926 384146155019111186 122805156063288734 216951582428172166) (.w4 9468855963953482 633428228767966 75031146856558 292663682467434454))))) (.seq (.seq (.seq (.w4 100841526428638554 307866492359742850 139410289812638154 11058937474525838) (.w4 266771656633687962 216951582194598362 371909900566997670 348827608276572599)) (.seq (.w4 128425739184968926 104365534312077750 89166976480517534 307865985553598142) (.w4 139410289812638154 16688437008738958 384149595302726742 89203733034504062))) (.seq (.seq (.w4 66921923485836993 62138545361717950 43701217152796394 111112756093200858) (.w4 106471095016819602 63264514233667454 89449310392878970 321375328199320110)) (.seq (.w4 361910718712713082 363324909554438466 6271611166370122 122796574837244538) (.seq (.w4 67349401615532486 348546197508654390 361910718712713082 155456279237562238) (.w4 268408854 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1784,2819571885945646029356856309440541),(175,189218266232149883167997259583006332813344),(1649,91056255771013073233179684783253823516),(73,2274922403764085118639695440235265812682997777),(2571,13691232334),(991,13691125838),(478,140201423929422),(2047,77076548051180304973914141)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 288206275289096189 67490675942434505 20481344102533182 231305895466828330) (.w4 62136440836660970 288443687850018538 266772417014075118 106047439143904146)) (.seq (.w4 88181431778870974 15977452310562006 46938007707127362 139411119001765026) (.w4 155455600527092366 363184811944122390 87153432685390154 196964750210042566))) (.seq (.seq (.w4 376967048402372938 46938007548921430 321384691237848226 156293746229711202) (.w4 139834392154278806 363179709537789998 180922079769241930 74202216858382)) (.seq (.w4 374722198071871470 105203800172472754 310397791239342574 147708497620967182) (.w4 383302803949292438 139964203245964242 284371818449539414 139826798589584270)))) (.seq (.seq (.seq (.w4 371905433815820334 7811039350990930 142637446759907438 292663682477392814) (.w4 102113189031910746 16677729548576814 104365113579345282 139967179658308262)) (.seq (.w4 216951582194602326 174307211837286730 132371757667126458 41167886505417102) (.w4 284362012983493770 104365113405285262 23014558970351494 266772167653134834))) (.seq (.seq (.w4 122798223986590414 363179709537790630 93248216484391242 62845787996785422) (.w4 57352525864708070 19774242154941938 23014558720135042 139408623477004718)) (.seq (.w4 72269209247623822 321385099298017006 139552942914739730 155449321285029282) (.seq (.w4 371909896237946902 132364211258828775 93240843258630018 101833384976911226) (.w4 237217698994916294 145456637491745542 28641021883781146 70667260854818)))))) (.seq (.seq (.seq (.seq (.w4 321384691480593166 270853400445913094 383302803949292438 25266637956910982) (.w4 111112584356892554 122805181905310018 347667418508241226 156573954097481026)) (.seq (.w4 122796574734356806 72980924048547690 310408228040935754 216951582428172166) (.w4 47922358216099198 371909260525110418 277753951408072786 328552296013177150))) (.seq (.seq (.w4 282955565884313926 310406338214300590 139964203364458254 16681139739365718) (.w4 72976646530075734 104367484453062986 361910718712713082 363184438354055490)) (.seq (.w4 264239077849080751 2463917647532878 104360767122906458 25265628639600030) (.w4 16681139874500490 384149595302726742 371908620861378430 62982987465137495)))) (.seq (.seq (.seq (.w4 55100172221613422 328552291590016498 103657139547737986 104221566908170870) (.w4 139408623472021858 156152514698750606 111112756124516666 139824921751530150)) (.seq (.w4 348547894022580270 60171897061183810 363324909651696982 283946838983027018) (.w4 499884803031154 27655769012895750 25270520415847182 122793795890384778))) (.seq (.seq (.w4 139552942921023962 104361591731464666 363325175939667990 106055091788556370) (.w4 41447192550123930 23714582684172966 178807801458658938 139964203364453266)) (.seq (.w4 16681139739365718 72976646530075734 60166610196303750 134484417851104598) (.seq (.w4 155455192726049114 371909900639079318 145038439912024146 27522560602214358) (.w4 321377132149023606 266771300064503474 155449321285026510 371910536206555158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 125611371873995863 25265559792190210 375561378667237258 106476051311823814) (.w4 156159288196403070 59468209619407170 371909260524848266 248472038061671171)) (.seq (.w4 268038586014696206 253260501266399866 106476446287079970 156152514698747294) (.w4 384147233040306498 371905433768241198 161078093790947414 282956553622329742))) (.seq (.seq (.w4 374715768505827330 71426115759050478 105203800172472754 41309689173445270) (.w4 147573704309023350 139408623423656038 106478954579438222 156152514698743678)) (.seq (.w4 155456279237561762 147750261910476822 375559252587648945 159113177465030914) (.w4 266771094040554150 139544469184124950 371909896245547350 130399929493262763)))) (.seq (.seq (.seq (.w4 41447892614318190 321093419430777482 301251830082511406 50886366768212402) (.w4 134483348403193862 147708849587428966 266771093992840222 106478954579430230)) (.seq (.w4 156152514698743678 384146722026885442 140009700050930774 342350986408559757) (.w4 42012834507362626 297592655434162734 159115423680899506 55241691197938082))) (.seq (.seq (.w4 111116518752584926 139826953240252758 139404229670021166 216951582188314014) (.w4 371909896499047078 280848089987852967 107320612542982226 332918611199725406)) (.seq (.w4 318702076131747234 205972563646417122 92537593881887018 106046962382735158) (.seq (.w4 305331241598782382 147989981187613186 223854672709885978 363184438509773402) (.w4 60734906165078102 87893033513853342 66641964633752722 147849990833249238)))))) (.seq (.seq (.seq (.seq (.w4 289149930942435438 309418199651651678 250770103397976230 89590808120330501) (.w4 304354059544890218 240590751473805874 152775231575359774 25544346127503318)) (.seq (.w4 147989981224304710 270151606892433742 223847474476687378 103805595363254874) (.w4 10109002585807830 65662875568906745 10065872228387366 147431343296023506))) (.seq (.seq (.w4 363184786402124378 138277793049772319 103797134189734462 10066954770124626) (.w4 270151606829646002 101970596267368466 309418199431981710 382218921805425318)) (.seq (.w4 22874315422770253 306460100951737362 138004770599537582 10066954770121434) (.seq (.w4 196540222558240946 205978138487365118 384152417159942238 363324909698755214) (.w4 133781933055453807 383310272937136222 176982406204399135 34410391095673290))))) (.seq (.seq (.seq (.w4 289567384794103918 196540222562050118 374014086788750846 271275733174521562) (.w4 223847474399226478 363325549590686350 138277118735197263 240035493744416446)) (.seq (.w4 233280309148975106 82402810911851230 157134795209255522 319547677880814394) (.w4 138425299437429158 374011720121261598 156012022355922650 270151606829648038))) (.seq (.seq (.w4 147428805006139410 383310272937138394 332891008728246354 289710875355327042) (.w4 172341870163072466 289152001100023654 383310272937136222 125159654122268754)) (.seq (.w4 92539114118517534 41448399356241318 381893861283015266 289717407928492550) (.seq (.w4 25689850940819962 6263125450890774 101969071422507910 288871939222077738) (.w4 223847474399223834 9413210 0 0))))))))
def a12 : List (Nat × Nat) := [(2729,1671246),(1497,1064699466442403092131320692766),(1463,7637573586149580185617),(1781,9408771799138311979072),(1927,9408848397717184561210),(2715,7637528550153306480657),(2058,5192878752922065813750144106610752),(71,23386334603482782658001042051486423890902789627921)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107324032223750821 363325175978601070 240027981975290143 2463397844030374) (.w4 289567384794103918 90010370602901574 137994320938992570 271273701734027102)) (.seq (.w4 382175924550831834 288871939222077738 383303048783271646 363184812102326490) (.w4 372051199684225110 343756986941115370 138279158695925194 210762749292914174))) (.seq (.seq (.w4 78745448748095298 133772410818857442 89585349169054866 41028188416052166) (.w4 306324461601883286 155871284649338370 110410589027766962 147431343270991582)) (.seq (.w4 363184786402124378 114041233628408138 286762964232380014 71788435144954) (.w4 333337521053435018 357264706224073314 382317607020603778 168395516875709398)))) (.seq (.seq (.seq (.w4 196540093655877474 43989289386319358 223847474399218754 363184786402124378) (.w4 178952434689813067 334885869609357338 381751135442502674 306467535385464666)) (.seq (.w4 25684782847567274 270151607174631262 110409902061330326 309418199431976670) (.w4 363184438508989094 72552711615980971 105212922990890842 89581264971440166))) (.seq (.seq (.w4 168395516666121158 196542279794231138 43989289386319358 138418487527672898) (.w4 383305380818528842 363183442077360730 270712777938675798 46797618179415658)) (.seq (.w4 304354067862455450 138425672944659042 101969071422515786 196542279794234034) (.seq (.w4 43989289386319358 223847474399218754 371910510680154714 80862926924523602) (.w4 375424906014426250 317154122645834226 44688909366792286 375463522356234406)))))) (.seq (.seq (.seq (.seq (.w4 39767460900837029 44688909583982634 223844317658024102 309415867396729262) (.w4 363176363971259022 240879570879422507 138278063401408426 219348126852785558)) (.seq (.w4 41448438052227262 303081391743240638 138416103898816970 133771174162539946) (.w4 77906444177451438 43982494748050678 223849261016617650 147989968340852762))) (.seq (.seq (.w4 101976033714835794 226347898204924234 95776072170144218 357971473328443226) (.w4 102113906182529578 147434216648674370 147994787145654874 384147486614292642)) (.seq (.w4 41307717774281186 358012335793186306 244115313450493065 195281402027775090) (.w4 289995511322968170 212584240309017514 147434216406324706 101976033714835566)))) (.seq (.seq (.seq (.w4 1062362328927122 27514447413051502 371899910371345202 108444305768874015) (.w4 164170905180769306 110690771193239674 1058849128123462 372464866046313230)) (.seq (.w4 107315356667548054 61433775782565186 52856378118441834 53131114304051242) (.w4 101831374727349522 196831228057160354 309415867484408806 106048908060855122))) (.seq (.seq (.w4 51301531149076914 81840951920495342 40744750653835734 100981714214914270) (.w4 306317516708188830 147994787020607594 41307717773503142 223843656078140930)) (.seq (.w4 368774047450081362 309411851355498838 223843325289769638 251434225372799587) (.seq (.w4 122655772874572466 45674423896315174 185283989642219070 309415867484409706) (.w4 305332714831547282 79588293096050798 342345201035840070 147854079591909598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 363179919857101478 302236842343834211 75984417522482 259883126253884086) (.w4 383301816146789046 77760673092538462 79591566107413446 79878972188066970)) (.seq (.w4 384147486614292822 309739377157538118 185288705277106237 147426756367421302) (.w4 87332127966962266 41307717774280114 306317709725345282 228073948789575786))) (.seq (.seq (.w4 102111350785643134 101973752936344206 100981671262358446 147854079586013854) (.w4 384147490908342770 342345201035839678 371905644135121530 270434566973925458)) (.seq (.w4 260157488604583450 122515035344666802 101126188454321250 147434216524813458) (.w4 106048908060861018 51301329346699750 342345201035839702 306317709725337822)))) (.seq (.seq (.seq (.w4 24418304290263146 103800540117407806 223854698437355454 103101236667459914) (.w4 166567750395432498 101829841330438942 206541655393899194 383308000814629558)) (.seq (.w4 105204384537579614 82685711888877862 77768386721811254 305332714871267842) (.w4 41449593712611438 22310059761534102 371905644135127082 145182475926218834))) (.seq (.seq (.w4 147997166371545138 223846087290724954 45678696612473162 54398533564042814) (.w4 107037768556809630 105204453106199182 100981714214914270 147854079586013854)) (.seq (.w4 78747141177281010 11480552847377562 223843484447869906 363184438509773402) (.seq (.w4 375145166276569799 104225552750022518 106050209624165294 206578531834470886) (.w4 641829181396685 367536790532194306 309704600791220918 105204384606388550)))))) (.seq (.seq (.seq (.seq (.w4 167691799091416006 147854079586019262 384147490908342770 342345201035839678) (.w4 371905455354348154 219201938010515538 71762469265806 259883126253882386)) (.seq (.w4 147854079611571170 24422470672124870 309418010604538962 371905644482203742) (.w4 221593037476764891 185288834180129318 309415867230390790 92537327480540102))) (.seq (.seq (.w4 89581784463771870 41449593492677094 357968368193569942 309704566376833538) (.w4 108691289228519506 342355294412415438 106050209624165294 357968239163548134)) (.seq (.w4 309418010604538962 108692457471021150 259875154888303146 110972254951377874) (.seq (.w4 223852417852056162 384147490908343238 263927427525842986 125468207802417730) (.w4 332920123018906482 138841026302516922 309415867165115502 384147490908342770))))) (.seq (.seq (.seq (.w4 342345201035840070 363176363821957754 289991207791536471 383302782345352338) (.w4 105208103979257950 84093172659719110 306317516530977590 147994787020607594)) (.seq (.w4 41307717773503142 371901929072961026 20055926663260242 127863978894229954) (.w4 205417971404311726 331371563945756126 101973753074229798 82404765204941714))) (.seq (.seq (.w4 77338073866373602 100980399916255390 305332714805990046 223843656054804590) (.w4 86906904615914330 345722900756367794 82693721954649226 147427031200631126)) (.seq (.w4 371910510680148190 45678696528848978 218354958635275983 205409532001454930) (.seq (.w4 261954315274626562 24145329154359866 139263238802973898 309422730688529526) (.w4 372359291545652142 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1590,113804688490525),(2543,8265073669318843678749),(1546,77076658601073343520530461),(2200,62567224448917410698190877),(1459,14278793336780563538079),(2645,306862529803710717474435917152225909036676004249652641310488197455599271356154364966871941436835778240529)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89581784654353053 22309295076352486 49334075368741082 41307717781490086) (.w4 82684517839873634 147427031200631126 205409639524141278 363184438509774338)) (.seq (.w4 307583642751641943 354732221770441974 372324412062893174 107322885553330334) (.w4 147434216598348386 223846155747402330 92537615241776070 77762579846858974))) (.seq (.seq (.w4 78747141177281010 84101096838726810 384147486614300606 353715136196061266) (.w4 3871378430301782 74455586115298 372471446100579258 102810597126637030)) (.seq (.w4 88881395519003746 95774968328823506 147428525864585754 106048908058763866) (.w4 98447438703036710 100981714214914270 306317516708188830 147994787020607594)))) (.seq (.seq (.seq (.w4 41307717773503142 23292404565353986 255695915479013594 147426618889801577) (.w4 41307717783069274 385946924419196418 185284779950672726 223852417852056382)) (.seq (.w4 41449619262480870 357968368193569942 217662248992449026 2470573983508562) (.w4 127863738373313150 147434216742528862 100981662696284762 306317516708188830))) (.seq (.seq (.w4 147994787020607594 342345201035839678 312795899036893510 371910536294898786) (.w4 197107805959596114 376406503562749314 121530083315614414 185846939431934110)) (.seq (.w4 372471145572533522 309415867484414650 106048908060855122 84093172659980770) (.seq (.w4 77768386721811254 305332714871267842 41449593712611438 11476747786716310) (.w4 371906614995518102 248057345134667858 122657817326583878 147434160686175470)))))) (.seq (.seq (.seq (.seq (.w4 106048070542238298 41449705161826790 357968325243896982 217662248992449026) (.w4 372462272124093078 126987970168559834 147425635226561242 147994787145654874)) (.seq (.w4 41307717776902306 357968367951750658 217662248992449026 166571237994830687) (.w4 106468620768576202 260825842670961114 120542430058454690 345445780936920802))) (.seq (.seq (.w4 77766904939223902 41307717774279958 357968367949129218 11481828551893506) (.w4 16680641750958742 371906383067294042 25267625797786463 45674986588802014)) (.seq (.w4 248057346147819998 147430321207181786 167691799097320026 147854079586019262) (.w4 384147490908342770 342345201035839678 363179919857096746 308852512611477834)))) (.seq (.seq (.seq (.w4 185854434074632914 312793665932823066 156012262655469398 305333217317167706) (.w4 41450194733174894 41870684915696790 342345209626036486 147854079591909598)) (.seq (.w4 93945221245413458 307584824089580590 354451459758297810 309415867484411118) (.w4 147994787020605602 87330577237345418 41307717786339622 84093172659987970))) (.seq (.seq (.w4 363184811951858178 326445026081023835 358956008618393602 99572256218619226) (.w4 138700696865803086 147433061221999582 45813288815501914 77762579863898326)) (.seq (.w4 78747141177281010 255660464679102810 342345201035843626 306317709745391918) (.seq (.w4 384153898789572714 383305380691905362 134169378817648970 309415867414028766) (.w4 308852512695101522 90997366923141842 106050458592158678 98448589809197542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42012835404514458 41589201342497958 306317709722723842 309422181051076714) (.w4 231277691732037726 358960878982333198 99575516204958406 134338182795564270)) (.seq (.w4 309415867457415770 97181608816615910 342345201035839782 147854079846975790) (.w4 345451531814633798 223854698545093730 379475095898892374 308886873284608714))) (.seq (.seq (.w4 35966565247558945 70637206045534 101824343925664154 106332938558311990) (.w4 313643004180499214 381478387611143738 255660189941563866 309415867484406086)) (.seq (.w4 106048908172266322 82685991052315338 357970919179356502 89583923486591138) (.w4 78754347985871334 217660973287933082 308821037043755338 108160146392687866)))) (.seq (.seq (.seq (.w4 109714443683170842 147430321214007902 106048070653649498 89018976225927654) (.w4 82693721955173530 384147486614300606 255695915479013418 197246512712059357)) (.seq (.w4 39909899410147854 309415867484406910 106050209624164514 384147490908342770) (.w4 41450014344546598 363176363932320918 40191365630699359 221737666342758234))) (.seq (.seq (.w4 255652922831997786 82688391940610090 147434216729020638 223846155747402330) (.w4 89583923486591138 82413522683109862 342345201035839678 329371832784857418)) (.seq (.w4 71247097044426 40462515404351942 91272472542776878 340518572965169690) (.seq (.w4 101270155626225258 106046962416953278 305331241657764002 147434216714478082) (.w4 384152417089294442 358012069513337050 321242587905069509 77901277286434058)))))) (.seq (.seq (.seq (.seq (.w4 368777208537877018 40892643699657586 302808334895744270 104219221976092778) (.w4 107033237295931410 243407339472358278 309411718210718662 340560625252247634)) (.seq (.w4 74047398417765 356424928734422430 106055501055724462 172339885647275966) (.w4 384147473732283022 39200610281564490 106893363138206446 312930288564374378))) (.seq (.seq (.w4 137997009577382586 376548636962524110 77907015318971786 172339885647275966) (.w4 105205771812022926 41449619201401290 147995809421658566 363325175785663142)) (.seq (.w4 89870436435929543 105212755472622750 309423065808183754 77902699051948250) (.seq (.w4 363324909710157758 312932389128414623 77902699051944442 340490652710676566) (.w4 312941288270531502 338829727445092858 288870526282967694 384153898787737694))))) (.seq (.seq (.seq (.w4 126990740414474322 384147473557299326 217655682204342315 41168140033787150) (.w4 89582188333703786 77902699051950682 84519692913552038 363184438485392926)) (.seq (.w4 89864972140652630 271279310903124670 172343978812973074 384147473732283022) (.w4 204678315022952530 65946231464855498 341084405065912982 64812038016140558))) (.seq (.seq (.w4 41174646885779046 309978061250696898 60449493935661758 354592326136696682) (.w4 147856429021210014 288866772481544530 384153898787737694 363179919857091222)) (.seq (.w4 256187754732660822 321243708956673294 242566694052498334 147425755393501538) (.seq (.w4 371899163091346010 69033835228014674 342486484064340590 113223930023316938) (.w4 97324618528134226 184297607348553430 175871222 0))))))))
def a14 : List (Nat × Nat) := [(2194,2596462903518262150493681603846191),(2543,113808715137053),(2282,77077691907009789081936011),(2419,2620634321449235953605101072858023643199021073),(2673,8892344067257374335115),(1546,2074206166245797413956615147285937461475409937),(1816,42373909246946674567959525698136416273),(2407,512545866539517620047942230033),(1311,190835121883627166155002369083229921570560854532005905),(1341,50244544518258321022582094938411581267278652554872420590252436914724840914797580244458259209435970942301867729260644631437934287163555782702)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 82688434987799225 104078535956570814 230605008366145046 385559104938384650) (.w4 147856428902974878 23294431724511250 304348029414607214 82404464499556678)) (.seq (.w4 88032563884263638 40886342809093306 88455867274955198 309420054892454310) (.w4 147992300484493786 371909896287365798 91414613641898070 280563861750220046))) (.seq (.seq (.w4 384566451872934606 303081391740357062 147434216567546314 357968179041472622) (.w4 384152417216561478 184623750009651674 128284645229927321 242570520868357266)) (.seq (.w4 288873137433676274 363184438224556126 50604895119059030 45395242654181242) (.w4 184581440192579806 288873137691893658 384153898787737694 338826012268233030)))) (.seq (.seq (.seq (.w4 363325175978596570 93944380222641279 124492760308321890 183032563221201466) (.w4 131525979825448586 61575621267098330 197531698580227786 384854652961493690)) (.seq (.w4 45398158700647414 309415880369310550 84515299359785622 147431334764028566) (.w4 271280796748679334 82404464499566526 88032563884263638 40886342809093306))) (.seq (.seq (.w4 88455867274955198 156019229092946342 88499783607855186 217651915248571501) (.w4 88032563908250066 84520663847740054 156012022252636382 384153898787742298)) (.seq (.w4 338826012179759766 302769324878141658 41734530150893870 147846116938941850) (.seq (.w4 147431334617747566 363324909426772134 347694050482889507 314202311905708410) (.w4 41448472435427518 81420131154333302 302797326837811458 184018095269026050)))))) (.seq (.seq (.seq (.seq (.w4 45531362929480386 316451985903521342 64812037979311986 132224173877036418) (.w4 26817125147026450 106048431449121386 104220871243534442 11470816190603282)) (.seq (.w4 223853315378449362 60458448720955614 184581715194351338 363184013308011098) (.w4 128257377817667670 45389229530751102 134335777639179130 288873137506819170))) (.seq (.seq (.w4 23303777573349310 363324909560856902 50597594804425855 303789369924453514) (.w4 368807847579552626 383301717096868582 104219221976092778 77902699051944754)) (.seq (.w4 166564670830349282 309411718287792902 45394671161780902 363325175978600382) (.w4 79449097694390515 309983975374917146 383301665877993370 89581788739870738)))) (.seq (.seq (.seq (.w4 357969038116328062 23303777724203334 363324909698750682 122233075172550899) (.w4 386405166214221154 147431334829564210 357969038116328062 23303777724203334)) (.seq (.w4 363325175983839450 290141986766759375 309415867484414010 371909737436752550) (.w4 359797315433047963 81138952537703578 302805186818542450 127865164302591998))) (.seq (.seq (.w4 155871280419376482 340525608094075698 166567961048847138 309411718287792902) (.w4 41168535198433942 89581788934775402 384147473777500178 340560625252247634)) (.seq (.w4 205691569506428925 63130390762034282 81137642419061922 84099890269329878) (.seq (.w4 79456703892362350 168544028188804242 147989981225751330 100841522255696206) (.w4 89581788739870738 106053125776803518 384152416962160574 363184343871193750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94058219678935370 85366875247544214 192319923249678718 315466522678725994) (.w4 20337192003635390 301818417911760034 184016742148934998 94655201757827886)) (.seq (.w4 49611942551685594 91269517630702782 121247783900742926 265650571400252290) (.w4 251146866363796366 340517602234014986 60735654526396658 147856428959468018))) (.seq (.seq (.w4 309416129265602670 147431334566497170 23303777769425062 184580486804078918) (.w4 166609089645062226 385982064586722861 50597723552555914 309423065587713290)) (.seq (.w4 77902699051948250 304348089285683134 41450130302502094 384147490906245574) (.w4 368848860403536210 356708164356089853 147434216667157970 23302978929893978)))) (.seq (.seq (.seq (.w4 169351384387623130 292667693845120270 309415867241277330 223843325602367654) (.w4 363184811897850798 45533745737869398 24711208401571170 84101642276641762)) (.seq (.w4 43288032905732798 304354067862455450 11475738250383998 288873137480208494) (.w4 384153898787737694 363324909560857238 310291465219118207 109707657482013714))) (.seq (.seq (.w4 316453403073514566 223844360655284678 309975574454538930 309414737623583218) (.w4 147433443570559630 363184438490376870 103093231815135871 108729874024041542)) (.seq (.w4 90992711223280910 79451451126647138 89588871041976898 288875392295569574) (.seq (.w4 166566118160803774 384152417088771198 363184176505362650 109003111183848847) (.w4 110692510802838682 90293512120377758 60731406793773162 89588871041976898)))))) (.seq (.seq (.seq (.seq (.w4 147425867248240806 371909900775268954 70440386673413195 165727633377265926) (.w4 108721099261413146 108441612872525050 251151590727551858 194150751791423794)) (.seq (.w4 166566118160800518 60737685929133874 147989980967537138 100841590975172942) (.w4 23302978644680722 184582355009214682 384147473801093722 166609089645062226))) (.seq (.seq (.w4 15985084480691337 179797301878393806 105206411682448650 89864260110590410) (.w4 79589427198370494 147994718299686042 110418066627039570 147433443456658062)) (.seq (.w4 371910536380355710 108129004987033682 311525778628224158 184580585713244378) (.seq (.w4 105212970026345050 243452393750995402 45389384333467249 304347195970101266) (.w4 147994718299686042 194193637354574162 274793263918424953 108166825367112750))))) (.seq (.seq (.seq (.w4 243412291581449614 88034041341480006 312933015924443438 168397488194396582) (.w4 383301816030268482 104225552758018158 77902699051948250 371909896499832766)) (.seq (.w4 104648709068793942 142640229749955170 290279924140150618 288873137691893854) (.w4 223843325341536350 60739949421988806 363324909698754494 138708196056404607))) (.seq (.seq (.w4 147431334760753606 292635852220860582 122515894498558586 383309461233011226) (.w4 77902699051950682 89586242494343102 363324909507521190 127870773677041583)) (.seq (.w4 15841636950938294 192741925238672242 237215448247108778 383309456703165086) (.seq (.w4 223843325557149806 92396598555773894 89581788891251858 166570245751775250) (.w4 1627 0 0 0))))))))
def a15 : List (Nat × Nat) := [(2248,71032693869550468670414987),(2534,8265073651722630701073),(2204,2832477776246697373860659278052997705656295440),(1379,5152326321276733008901622872662155),(1311,7637600635239229145117),(1183,581899525947555723879385374737),(1729,581899828179357423953534484592),(2539,319901650567456933459968658603450720034833),(406,1440700722930896533904690750729234029901758719549279281169)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363184811867449277 357510152110942538 91273876946487650 309423065545901326) (.w4 309975574454536414 288866428668547710 363325549439821758 339073541144389714)) (.seq (.w4 128142254108901446 384147473801088410 355436612757596490 311813257888999314) (.w4 223852418006322094 357968179033481234 363184438509766878 70163884191754326))) (.seq (.seq (.w4 84093254544857418 167128909232932634 352761269845566190 243407232305139558) (.w4 11473217292931406 64812050838132954 166572277172341314 357974617135581350)) (.seq (.w4 363324909710151774 373598573183215946 309423065791795062 384145351867572242) (.w4 45538031839324246 383309461233011042 77902699051950682 384148057634047770)))) (.seq (.seq (.seq (.w4 344149251882428350 344219795392891554 139270145294143209 78603135010940470) (.w4 357406062244729502 288870526282958618 89590335660036190 371910536247314654)) (.seq (.w4 145287180836350034 13019083296679790 79605188067578 205690968168540054) (.w4 25265594144205442 70300525214108598 101827311773223902 63123166855369838))) (.seq (.seq (.w4 45531362985976610 128145578437444770 302806260426803462 156012262655987818) (.w4 100845241647047258 79870378018805122 309975574454535986 357974617135581350)) (.seq (.w4 371902083954315358 227750419775563858 227829892480566686 70478208164892185) (.seq (.w4 70440502428770157 167691116152686878 308860210088839510 166564563388278702) (.w4 288873137433676274 384153898787737694 371909896350531910 329824300963965014)))))) (.seq (.seq (.seq (.seq (.w4 320117259228876506 309423065762956558 147433443570555098 363184812097604526) (.w4 27487854383540554 106895343280914434 168685328051669866 50599037730496474)) (.seq (.w4 341360163300250310 101968560473706214 223843325362899858 79589564651735982) (.w4 89865119104043230 309413745682621118 78753549254464394 166572066762589338))) (.seq (.seq (.w4 384147473589407854 375182047379532106 176414559772284501 264386326322413570) (.w4 45532488323236782 25264224145836858 194157782743453414 138697304077175782)) (.seq (.w4 312932371764939258 41449593625184478 304354067878447558 156012022010679934) (.w4 288870526089765466 384153898787737694 109674772306798674 108159266221663270)))) (.seq (.seq (.seq (.w4 105203839000708234 313073087687762622 168395787267803646 383304182540471362) (.w4 147431334681059930 363184812147542182 376265911201409110 166607444463526826)) (.seq (.w4 80296796425569 157277289465451878 275364524932664122 104219221927602530) (.w4 223843325341540370 60730960070773730 383303809055396478 63131687913988698))) (.seq (.seq (.w4 302799182283737126 371910536229884238 361601168589924434 121530697659386738) (.w4 288866875629578422 73396526827901022 339080202630670666 128282703842967622)) (.seq (.w4 372751645662186910 107037691050396498 356704247386933746 147431961894785826) (.seq (.w4 302799182283745214 371910536229884238 95916834572838994 45534249245026894) (.w4 81136426987628898 101969067127415198 89588871041976898 356704247599401126))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147431961894785826 363324909710157758 49330195930392906 84093172666534298) (.w4 56227287485319746 101967044348806290 357968179165203346 172334272125012970)) (.seq (.w4 384147473732283022 184584047161190298 92440433273678154 192751627516580605) (.w4 15833704122616798 159810663142462138 169097636406038238 301680313242031094))) (.seq (.seq (.w4 87330126301960350 89862151429230442 84093172667583434 304354068071910318) (.w4 39904337468394050 156012022356968574 100841590924845658 357968179033481234)) (.seq (.w4 11475738250521254 363184176505362650 232569736899365443 339106980472487990) (.w4 128149306655710554 6263499302046578 366694611886211762 380774730229949914)))) (.seq (.seq (.seq (.w4 139261696868944410 193728230162238290 60730960058057030 73396526739169986) (.w4 41449593533959090 147849488475556098 309415867397638366 357968179104656014)) (.seq (.w4 363184438490376870 243410595302647259 92545303189327718 313073018969457818) (.w4 147856429142712374 147431334760747342 184580491223959718 89582231192666438))) (.seq (.seq (.w4 363325175978601126 373590100361912375 309415867484407578 296890083878742694) (.w4 383307446892697042 223854698630549598 49330196176545726 56227287410739622)) (.seq (.w4 309976884422575250 101976007989070046 77902699051944850 11475738250520510) (.seq (.w4 290142055441176794 356745436404984138 340947953683992421 290141217918364026) (.w4 223854698630549598 290168336434538430 355998575613777297 24148116638470910)))))) (.seq (.seq (.seq (.seq (.w4 128144620720687834 286895871929814758 169099582100935670 16678777677874590) (.w4 79588692696434186 312652563111938342 106189181679371418 88033736438516014)) (.seq (.w4 303087039834688430 11472925217202634 309416129258269326 100845241649138514) (.w4 77902699051947394 184580491248347070 92440433273678154 258889824712203581))) (.seq (.seq (.w4 34974432188900330 49331347994903458 107456411696436166 101120506024237906) (.w4 108441381013889238 223426782234741166 204985408077365958 108160077762070206)) (.seq (.w4 90574175447491178 110551876314671566 40463258657033298 147988735349956086) (.seq (.w4 77907015433523538 110414192564316094 383307992107389618 371909900794794078) (.w4 344176913532299346 312933179092960374 90011178243393722 110416795317769098))))) (.seq (.seq (.seq (.w4 309423065664522818 77902699051948250 363184438509774782 143206288342362198) (.w4 375987516618117078 15974441632078678 134337177520640686 169101175403515454)) (.seq (.w4 102110788303661426 223843686140551770 101975977883143110 79591548912208866) (.w4 100839731258133326 78748493905724662 155876009051227290 77903832728932458))) (.seq (.seq (.w4 363325175998130110 85503828098132050 333022692425408182 138841275446001966) (.w4 309422760904829510 40895392344119514 85499877537679610 79589495722153306)) (.seq (.w4 155876009051227290 288865058792476778 107033971954094174 384153898787738750) (.seq (.w4 373352455736076618 17663218580783717 361067376009871362 25132995451628034) (.w4 383302451856874922 357977525033177182 343378750 0))))))))
def a16 : List (Nat × Nat) := [(2215,626468692572271943724070191133),(454,581894690244416885200694247502),(2445,162609931640623935243542667),(1618,581898317464818300627685990539),(500,5285582903072505760083926039035209330782060590),(1311,113809117790237),(607,76771030302320181024239727141356691601),(2652,71032435615090001865981981),(2619,31583668420124001793957846877337600181882433072996470686389932369505640016466461751222298)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 107172308543018109 371901959250969710 268326073190033490 300826383533802450) (.w4 371902083953525450 257480431245368747 24419073297948254 368670004860494058)) (.seq (.w4 366694770914298738 298579742027875854 104225552969698134 63123999806917438) (.w4 80854935088465958 160092000469584370 85501239052797134 79589495722153306))) (.seq (.seq (.w4 155876009051227290 288865058792476778 107033971954094174 384153898787738750) (.w4 223854367667063782 298620849419397450 223283995991674029 103098690837485518)) (.seq (.w4 122230833140531918 23296553570077490 363174306380712434 329364879232936266) (.w4 71247097044426 383299316202283014 288487754560768998 85649742034051865)))) (.seq (.seq (.seq (.w4 46238808362125706 277891284120444090 10633344763497330 103797868627955042) (.w4 107172815283890766 365430757667055986 63123166635690590 312508857798952106)) (.seq (.w4 382315863241197834 155871284649337246 100841522398564690 101263000273362962) (.w4 107036492785453286 89582647804494486 363184013006809766 333031750519564374))) (.seq (.seq (.w4 138841275446001966 343902479041500446 383302773714389294 77905031238324318) (.w4 373871871637261118 384148607648868978 288410536409377098 138002004476109834)) (.seq (.w4 227795013319199022 147434216474871198 101263000424222826 82092029315302) (.seq (.w4 357977469008419414 223847212251548614 338266634902284618 383307446689014794) (.w4 147431334681059930 184578579724446374 382316597826224130 371903050062964670)))))) (.seq (.seq (.seq (.seq (.w4 50880687943166038 82693700620855186 309415867442465110 384145420522297562) (.w4 105212196966827254 338308821144775282 196544998823104045 384152417088776846)) (.seq (.w4 107036492840897362 237213038796014230 106056622081117102 373172281648940142) (.w4 267193799363896718 63413429137382370 41730217967159338 315891157464978718))) (.seq (.seq (.w4 84093172741776942 39910466369557130 89581264972615530 104219222119091142) (.w4 77902699051948250 44695875740699454 363176355356939390 334861337860188490)) (.seq (.w4 260016407548200046 291541918468090470 80159442241268366 317158761175909622) (.w4 105206905728600230 88032563908256202 384147490980045222 381937442533740882)))) (.seq (.seq (.seq (.w4 356420805305771973 82688391945981662 309423065848285526 80154498865633498) (.w4 357968179191547126 40893528331981950 78745306980223422 382322636411307162)) (.seq (.w4 363177850029936750 302913915118627146 14855778628476098 127725762540405422) (.w4 286903139014478698 156012022047122826 40471315843588114 382323065950644838))) (.seq (.seq (.w4 152915939161999526 383307446693335314 384147473732278490 363324909698754494) (.w4 152921346536935675 309415867484409562 357968179191552218 382322675082007678)) (.seq (.w4 358216760130349734 288875392287835550 184578579704778846 41168393294129086) (.seq (.w4 156012022282258882 304349485127371094 338168087961610866 372887684111607033) (.w4 383299037253926914 40465277402681438 211321016529430858 356280827102596510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 338128307813557406 79589616079277006 152916398650492150 303080867713845438) (.w4 147431334617878638 317161217973496422 101263069211592870 309418199628059774)) (.seq (.w4 363325175978601126 28359770174822303 179659270118244602 101972417177388050) (.w4 371902083634234006 142643949400268159 298997565181856918 102247479749582206))) (.seq (.seq (.w4 107179966334051210 84093172900501406 381894423832629498 317155140578772122) (.w4 23303721884918182 156012022356970466 223846155747402330 80152377020063762)) (.seq (.w4 357971434523011750 382359659285653834 373729626828377645 79598201696620370) (.w4 41448438052226254 60730178363525370 147854019666054086 288866772401852750)))) (.seq (.seq (.seq (.w4 184578579704776870 147426738941405118 384154642101510746 88288996268648530) (.w4 273954770369317306 156012022348064626 184579662295271590 384152417088769882)) (.seq (.w4 363184438508071566 127729215807727999 357554419241517774 288872982814861706) (.w4 44686598631000230 382317607256003710 373733599742465490 384152417159942238))) (.seq (.seq (.w4 287144861094979670 105211337926059894 138285987777811178 288870526282967694) (.w4 384145420544053342 382324311538468086 267166343968270418 243407438292518006)) (.seq (.w4 309420656307538886 382315833195436250 103095950522911574 373737937353250098) (.seq (.w4 77902699051943158 363319459396659134 61159193134213202 50597650569175742) (.w4 80151664095992582 184578579978199730 357968179033481234 190956675122408102)))))) (.seq (.seq (.seq (.seq (.w4 138699404270308921 79598201571054938 40884564766951614 80857426183783578) (.w4 106048431278983426 304354059482114638 309416124963170958 80153090055801682)) (.seq (.w4 44695558129527410 77902699051947134 363319652670187454 138671148788951370) (.w4 382322829740155550 357971434799568178 312510159493728558 340799926815402366))) (.seq (.seq (.w4 70414330244567134 340797054553236970 343893605604074142 106048431570621782) (.w4 382320218357703258 41731184393655602 44686529894228754 357974617224055014)) (.seq (.w4 312510159493730398 363324909698754942 312932552307542247 312510803455713250) (.seq (.w4 101272290498385202 357974617124705406 309415867222399194 223889247397554854) (.w4 71294506966137 40462712972192202 95777120142036830 215825020858868262))))) (.seq (.seq (.seq (.w4 83255834565746714 147434216505677626 105208103979258190 147994787035941026) (.w4 82403399346095266 342345201035839678 384147486614292850 345693477308803402)) (.seq (.w4 105204294238406110 185283426789820578 305334493135309170 41307717774282862) (.w4 145177944797849090 39909297857564698 24139715608775982 117446119271107826))) (.seq (.seq (.w4 82404172478485742 305334493135312518 41307717773496430 205551600929678850) (.w4 384152417308449162 116998258482030922 164173830275929622 158409451543009586)) (.seq (.w4 86770084004957478 118291733772702658 88881558658680294 90992793084037946) (.seq (.w4 22457849567972002 87330847880317922 68892815265303010 40887090160535830) (.w4 41870684887385222 89584528866085234 311921554 0))))))))
def a17 : List (Nat × Nat) := [(1898,2475556962712549297041375135775826842742931472),(2049,189218266232120170491655618586538737524752),(1590,13892173853),(1634,1008920126655905870),(2379,20594195860046027704826844979386632941534947221119618431760002110848764278531207535362316491983055974910591885340)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 312370143216870701 205553370356318894 82689027626838670 230041615988885666) (.w4 147994787074875906 342345201035839678 384152417088772314 226773499407312978)) (.seq (.w4 97182472160216786 305332714889742818 41449593427267694 147854079832425622) (.w4 207282485764629030 322784442511730273 82411186240162014 306325590951789722))) (.seq (.seq (.w4 40192133517512810 118299245724248611 24146699238053634 205412117471890698) (.w4 230041697705462062 223852417852058254 106050209624164514 82413522683109862)) (.seq (.w4 342345201035839678 183743233401399378 118157412949756222 223852417852058254) (.w4 306317516512633318 41449593712611434 371905833421833366 102956169912756306)))) (.seq (.seq (.seq (.w4 368102485266468142 106049307691390098 104218633498724566 205554121974939962) (.w4 306321334701075086 78747141177282666 309421815695606938 147430810777491674)) (.seq (.w4 346681306901981862 305339831583577250 147854079586013294 342345201035839970) (.w4 37655165069404242 77698137920390 248342085273329342 116609077200755366))) (.seq (.seq (.w4 117455005651241934 317436654143740194 89019697740581858 115897659022052330) (.w4 354028332458118134 79878057622179118 305336812205708934 41449705096417390)) (.seq (.w4 205554122185835670 306323434918062734 384147473732276330 118261442723522890) (.seq (.w4 307728842736871970 118722875624459562 312373046678332374 230043716342581470) (.w4 106046962420353214 306324461375391906 147849230852498946 223854698630549614)))))) (.seq (.seq (.seq (.seq (.w4 39202628885915730 302801364186503634 291538216157384662 104643461681054882) (.w4 376692647490166810 383302155412505990 223852417859915882 147431334653004594)) (.seq (.w4 60731462840944806 363184438490374658 103380874298826243 73116258381929082) (.w4 103663212697687530 324618191849719662 34411383235740734 145736759446274642))) (.seq (.seq (.w4 359936128870973770 22454538197867946 39899823405728786 116604627710446450) (.w4 366695135939202350 63123003674141458 81277164431148194 302806260426803450)) (.seq (.w4 100845241697243242 84655452622883670 205550282460965318 79878328192674446) (.w4 169098877644244850 89588871041976530 384145351867572242 363181337470895370)))) (.seq (.seq (.seq (.w4 227750488495040842 270288783842806062 78434215229729446 259452753220012542) (.w4 7530128005994458 144889259294269858 16688995578221442 110413217649856786)) (.seq (.w4 376825361791127378 291541789572016630 223852417824788014 105203649990429490) (.w4 383301665832640302 50603882410871658 306319642652647882 41449593403671858))) (.seq (.seq (.w4 147993717772585414 371909896287365798 27520768878028886 372886614654913370) (.w4 97323261010707118 118293443221458218 175997389925193102 376264198729700026)) (.seq (.w4 78745053889759454 280843502782843174 41448438046983330 87893252573044698) (.seq (.w4 85077355833526718 270295634535451566 147997166444152074 288870526282961234) (.w4 384152322534740062 237460713766594642 295337621585724118 148553205885247518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100843171515665310 306317520938800514 81277173191478558 2465382133466578) (.w4 110409944924757966 383310272786276954 289332175195940950 102246114207009961)) (.seq (.w4 110409944924758530 309418199404718586 377856669563162718 70426729848121) (.w4 25555384193457362 16114517847645726 264520320931400770 286480505600149514))) (.seq (.seq (.w4 309418199404713646 302799182283736834 147428517111730510 363325549344795278) (.w4 12850575773870410 75091205226866 300974633117096462 306321055785624154)) (.seq (.w4 39767460030022574 138416108204263758 125194824376458782 102388251505131978) (.w4 110417297988849490 264522343696900046 288868211359549450 60730960070772902)))) (.seq (.seq (.seq (.w4 309418199404716546 383299934799992274 81136426978051842 384147486474183070) (.w4 361597865760073810 110412457312322246 172337266058799722 309418199404716546)) (.seq (.w4 45399563245131218 237605325323446926 383301743000748346 237682156861460574) (.w4 101268201438255529 60730960241039578 24984046051336706 384152417088774170))) (.seq (.seq (.w4 363325175978601102 300976574347258367 333481299126717366 51721712174565094) (.w4 160092975465432502 378235369398411466 24981391883179354 100843171515665262)) (.seq (.w4 89582647668580370 196546733743736510 41731132794144010 43278205804677382) (.seq (.w4 302799182283737278 142642102477853006 40465277330202718 147430591712531234) (.w4 371910510680154714 110382389643520086 9502900768022198 24277901883415394)))))) (.seq (.seq (.seq (.seq (.w4 295341517252794838 77907015318963326 41448618439546322 147849488475556098) (.w4 291542060219568374 264524933534654978 383310272937136222 152676078297884754)) (.seq (.w4 286338101703940705 83811401603946486 142642703777730394 78750697395134558) (.w4 81137642419061922 155871284649337246 60730960070772902 309418199404716546))) (.seq (.seq (.w4 45399563245131218 264562643525249678 172341878568853445 118158469527179090) (.w4 384152417159942238 138244658536458894 235247511448921546 155167434213625886)) (.seq (.w4 198798731239426974 2463694203584970 289578920987528258 288869606965714970) (.seq (.w4 196541755850033318 118160754522129674 309423065629923546 15277256654006950) (.w4 264519320120786966 172336303732630018 289613650172651606 104643461530852913))))) (.seq (.seq (.seq (.w4 362614036472736262 172341891657830358 288727181462012338 196547974977235538) (.w4 309415867484409118 306318220957919910 361597865520465162 24983341862289858)) (.seq (.w4 384152417308448466 44695303698491722 381022718644520638 45535679382620110) (.w4 365428176648867058 115900931664716550 41730591663531514 80856167442351242))) (.seq (.seq (.w4 147989981150775554 223852417860047182 77902699051944754 306316996767188234) (.w4 363184812060510430 341643539790407766 147426056067950630 45397188199391834)) (.seq (.w4 384145729764395350 15839033344367966 53948069865400406 341221422907589742) (.seq (.w4 44687414898658374 50184466070309690 193728230401974986 82121490613343954) (.w4 167691116152694326 2335 0 0))))))))
def a18 : List (Nat × Nat) := [(2696,345766764207720089304546098689219135782959),(2176,13892665422),(322,13892837454),(2687,6021783806897043647233636987025231922052980753),(1879,129207650345038),(641,1058465773091946574),(2427,702366734268476551638415667253642816208904),(583,956032868147815239435744327022872606688207447797467887408436891387240389695365148)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147431334545131805 28788987627380062 30335395171607130 32729366991935706) (.w4 90286309488918530 363325175739130370 219484022833522770 120544976758050330)) (.seq (.w4 168963994139690230 344181699105203658 90288216306680970 45390217396297746) (.w4 306316996767189958 79877967484229330 371909896499830110 288445104199542870))) (.seq (.seq (.w4 44695781273446982 118572569094720502 63123166880140510 81137629534160010) (.w4 155871280498680514 77902699051948250 89582647638303234 264522382260635870)) (.seq (.w4 106479633342212750 378278272123341318 121503202106223121 314901356522318274) (.w4 155870305373332170 90292541456975114 344175935140989270 77903317331412106)))) (.seq (.seq (.seq (.w4 89587483866505234 71294506969766 105204509088750166 371910510530865662) (.w4 379474932690266194 79869751123452530 40894743793830866 89581788758739130)) (.seq (.w4 3881759582782150 105208511713050678 264522382262348286 147431334760753806) (.w4 363320657620052646 378489912013695058 380768661437613302 3880784622594578))) (.seq (.seq (.w4 78601889432010806 378235210599176790 77902699051948250 205549835588411906) (.w4 264518547045952142 363324909698755238 145317987445025279 165167127151843978)) (.seq (.w4 28359770048236466 205693708403671410 63123166855364610 41739546836142986) (.seq (.w4 40181323895080090 81279518129982342 232721065730050306 84093228702180034) (.w4 45531362940619702 147848268531433786 223847736345563246 60731462525455154)))))) (.seq (.seq (.seq (.seq (.w4 309975574454536414 306323958909175974 205547611048841310 384152417308450142) (.w4 363324909698746886 128141820513258019 314903808954011162 302799272794462542)) (.seq (.w4 40885513865464058 79167236012574866 16680177948239354 205548487015075946) (.w4 77619162510076558 77906272484394130 147431867317553650 363325368997980838))) (.seq (.seq (.w4 381014321991592018 84098386866538442 190208723489068374 155870326834267406) (.w4 46656914840298074 77907659508484306 363177587948194290 108686951311550550)) (.seq (.w4 302808257723303158 77195760091334906 79456751168325818 41168084370655750) (.w4 89587483803591274 223852417859915882 306317520807075858 363184438194285222)))) (.seq (.seq (.seq (.w4 25551101066455126 198796871295110874 193728230162633066 88032563874433190) (.w4 101265383980736934 2474440309408202 118150652928265774 306323959109195994)) (.seq (.w4 147428517262204254 363184786086636198 293478761035540566 233281417117761590) (.w4 102812817633782118 105204350161326798 377954736208676046 196549671510278214))) (.seq (.seq (.w4 138276259600073994 102251697385703934 78744224656856526 147994718299686042) (.w4 118151662216483154 77906272479156442 384152417088774658 363184176505367182)) (.seq (.w4 5847170858524891 233272389196255190 103794677545902738 16115827726682802) (.seq (.w4 320111315299012434 90005843659787434 196402285474023606 81988402460689874) (.w4 41449705299579250 156012022282258886 147426124754781586 77909897436272858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264525397328601602 371909900775271078 133781842635432155 45393838192011222) (.w4 127730804945650122 223846580900930442 264525457629192650 384152417088776846)) (.seq (.w4 225364934809823314 363595303442252558 291538044601311554 101261114921000986) (.w4 41448910503873454 156012022282258886 377954736235943378 118150652928265774))) (.seq (.seq (.w4 306323959109195994 309415867484413278 56411636254714534 185565498859266073) (.w4 61576871017781698 189511388495941338 110413698584748854 138002876354463298)) (.seq (.w4 118155119748122002 100845241840249486 306317520807075858 52426142772430090) (.w4 88032563907462350 384147490870337958 363325175978594642 40462713180687647)))) (.seq (.seq (.seq (.w4 118293477495875058 105202657881033950 41449593518760394 156012022282258886) (.w4 288871767531784698 102958820800794718 383302155352211906 363184438509773402)) (.seq (.w4 211881935083513942 372883977573172286 205556389707716826 122520631628868238) (.w4 88032563907466122 102954233841000870 118158671417773458 306317520938802526))) (.seq (.seq (.w4 384152417088767242 248377570371381578 1900074387972245 122655807315836930) (.w4 197673685965278042 122520631761243518 105202657881034130 82685840692020690)) (.seq (.w4 312932547768030090 102951850133626898 309423065684050370 341782521783847902) (.seq (.w4 88032563910877698 118153882583376294 371910536338547146 378910934764693590) (.w4 259590299420655726 341781752829903162 306323959034216898 118155394316308574)))))) (.seq (.seq (.seq (.seq (.w4 363325549590686350 215259854874387955 309414905155486966 363177587948194610) (.w4 39203234291755094 184017850273835366 15975068875818110 223846585249500458)) (.seq (.w4 383304822409595822 304347384885748314 88032563907466122 106191196073173414) (.w4 264519715280325114 306317520807075858 363184438470322854 61159339231782998))) (.seq (.seq (.w4 288866772234999782 100884682574991454 30330095021524477 105208104038367234) (.w4 50178062216530890 175995611512768806 110560994637973694 46796535875963698)) (.seq (.w4 147994718299686042 312932547978137938 147431334718934302 309421798762547366) (.w4 363324909698755238 256636006403713383 354176788029047722 15974940078705710)))) (.seq (.seq (.seq (.w4 106893199852899406 24990582938604218 223847732223740930 46797905714021642) (.w4 383304822412215502 304347384885748314 88032563907466122 106191196073173414)) (.seq (.w4 264519715280325114 306317520807075858 363324909698755238 117452342730066143) (.w4 11048401831928782 115900931689221418 383304822377748698 176001517133439578))) (.seq (.seq (.w4 303080867713845438 312932547839987822 147431334718934302 79880248040163494) (.w4 260543813635483730 175996139834382626 303080867713845438 120541996076568686)) (.seq (.w4 320111319257515274 79877812616365458 288871767531784698 205556449811828830) (.seq (.w4 384152417308445982 293480801137010770 70426729846242 128285306593418374) (.w4 260579336138461902 106890459576337534 119377466 0))))))))
def a19 : List (Nat × Nat) := [(2692,5517478990371843493265327033384977),(1879,15772278862),(839,15034081358),(768,4460685364099335486894822975569989905961680912),(716,66469391645481221182567223542414450827),(567,13892173871),(823,113809923096593),(910,265436684575486603889830575726430553576523880356964767444070274762732044545314864259801684118141898293265)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168677558552694321 223846512181453706 82403120232465674 84100092134889170) (.w4 78747995874855214 147994718299686042 118158671417774418 77902699051949406)) (.seq (.w4 371901250730664450 110516680385964118 309415867237600050 256462499487484410) (.w4 203858254058428294 102246556270920318 353885649589832526 60175045506703030))) (.seq (.seq (.w4 105204831026351402 309423065684052182 108159197268349834 312932371711198474) (.w4 118151498876002322 88032563877709006 304349579677475238 384149805896637790)) (.seq (.w4 223889247397554506 50175992240868369 312932242830334170 41448618437578014) (.w4 264525397512882630 309420716414535846 384147490761281874 13128533172496466)))) (.seq (.seq (.seq (.w4 301530453226882010 132082160757703002 104077664120277954 349245671634439894) (.w4 99018523325566118 385981866989520394 263814885214063446 51303326496663146)) (.seq (.w4 81278903904963142 15843479411164322 342918587849053906 41307717742824254) (.w4 157566100164905838 384147473584694794 342345192445642910 363184176304302554))) (.seq (.seq (.w4 71255873594187 263542674379182130 11470588507265018 384330245873278838) (.w4 384287790342151441 69313924096010970 77627236799415466 101263764678444178)) (.seq (.w4 11473307345813954 383302739467774426 384147473589407118 229622413229402442) (.seq (.w4 132085386380247598 318280121589893142 104640953595400014 41450194735532746) (.w4 40744750638892182 344456271951366406 342345192445642910 106470643786255214)))))) (.seq (.seq (.seq (.seq (.w4 22311094580481190 137295692712847834 383310272786272594 137819546968467786) (.w4 296043667167717922 15836135000841294 205558605823544262 113929747878448082)) (.seq (.w4 53842571447567882 102950870838093330 41589201342500970 137290680502126002) (.w4 342635115698399886 41026234205802690 384147473589413378 107321760305029343))) (.seq (.seq (.w4 296045385117149178 113929747878447426 147848457685370378 98447515977321162) (.w4 344456271951366406 342918587849053906 41307717742824254 77627181024611182)) (.seq (.w4 343480287877334162 384147473589407938 137826491930583882 104642525545441826) (.w4 3871120855735562 24980979615596546 11479805583761882 205547585021094362)))) (.seq (.seq (.seq (.w4 384147473589407550 86739178555124366 205555152734324226 383303310634846534) (.w4 304954040709746782 132086331338590125 307170067654054458 331227175761420822)) (.seq (.w4 220465629939960998 147847997860812794 41307717748985966 94508073187476666) (.w4 69315276784731274 77627236799415466 101263803333149842 205551179836883394))) (.seq (.seq (.w4 384147473589407550 137823914950208142 220469478469871942 352339495505701026) (.w4 101270984530663094 343473076780466626 383302739354129334 157565318681399106)) (.seq (.w4 77621331499487610 41449855386059922 384147473762944150 322366270804169042) (.seq (.w4 215968343942433674 41449116651422858 137295692787418262 384147473572113038) (.w4 137823914950201682 137713859592661538 358950966223378554 339532916564623674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 317856964206726978 342635897415340414 97183842160544242 41450194735532466) (.w4 41589201342497942 41026234205808190 15836057764832770 147427280151320274)) (.seq (.w4 91596004067322534 307303327692820301 263822929687808854 41731145778669162) (.w4 101266895990228126 137292214050031918 384147473801089362 274482988260730962))) (.seq (.seq (.w4 278871532904448066 180081151056783690 244680633995953174 70383796814710) (.w4 153615808231972630 133630982138173434 98457652180751602 77627236798891162)) (.seq (.w4 15836057707152530 205558605823544238 156011695696192030 384147486466321038) (.w4 371900082180655366 98451673586248411 77627236798891162 156011695620686994)))) (.seq (.seq (.seq (.w4 190112885646502542 353190238325509957 25132858193940182 40189746303009550) (.w4 385976764617001958 41307717790666126 82689547223239534 157848790661800386)) (.seq (.w4 147988263164119998 342345218216233422 147434023418138434 386018829494987430) (.w4 67485736687704205 19779065386045098 125049456786875514 103662332169101906))) (.seq (.seq (.w4 231311573406124038 190074243725856470 27522161298442750 385973324441780226) (.w4 147856235883204418 59462849441630922 40744750654883750 41168084339197874)) (.seq (.w4 314484190544462990 156011695865661742 157841914428598926 384147490709250470) (.seq (.w4 342345218216233422 256038779497031762 54115091417473378 52429226521207326) (.w4 41307717750294962 81277142956311878 205557549289637026 91559015528991550)))))) (.seq (.seq (.seq (.seq (.w4 147434216540933950 384145076893453138 278140513690396758 283377580921785246) (.w4 133641165270748782 256078412102831946 50041761518261582 147848457687598594)) (.seq (.w4 47500545226245586 41731145678914698 205547585023837342 41448588426814994) (.w4 82686416496166038 383302739361604034 137432259806563154 156019229092420938))) (.seq (.seq (.w4 74249351601956946 325177997788254030 113935881125036610 103936170909442454) (.w4 334750784235704022 41307717748982910 41168084339197874 304065866982032526)) (.seq (.w4 147988263164119998 342345218216233422 263816616021787878 358950966223372998) (.w4 205557566441062850 384147473589407550 358997231923833486 276906315100527813)))) (.seq (.seq (.seq (.w4 40181564677884778 90003850920794538 2463243535454026 137440622161887942) (.w4 68894112294837578 303081391808252862 101261106140750274 63122006958477422)) (.seq (.w4 42012835404514458 205550282485073062 384147473589407550 15879235071060622) (.w4 366699873274500449 63123931099900238 376966073473894438 137715839313314506))) (.seq (.seq (.w4 147427280151320274 39945612128889510 113927342782359749 353182516207092702) (.w4 318560711587204934 41449855391434254 41589201342497942 66787954822030850)) (.seq (.w4 346007317768768574 383302739467774426 384147473589407342 229587750950086986) (.seq (.w4 10636888107189214 223424488754319174 284082586944215242 133640083015668338) (.w4 106046464274007150 23296261562377762 37200494 0))))))))
def a20 : List (Nat × Nat) := [(1108,1695822),(2730,212356968438224973174118815867188227055633),(1350,116972908172193785979715656),(112,621539634362834961),(283,11321834382587781077606006261967809886660612236870395406493813270267952991520779140513777091846380041639415346424404278222864)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137721315526509677 137440716639766378 92536326729044078 40885977719964826) (.w4 41026234205799558 262687864383940098 383302739291081790 156019010269548638)) (.seq (.w4 132048987823352138 279305054075955202 23295196188050094 110271548061329882) (.w4 40462515629789006 147434216523503314 284187342118922918 11332844796585238))) (.seq (.seq (.w4 133640083144908050 137855387186695046 106048431320145322 147994748431700162) (.w4 77617985439466802 15975047143818386 205548336897131158 307301970426136426)) (.seq (.w4 41731145778662798 110275839001691294 383303310634844610 371909896499826782) (.w4 137576218595728811 98871291970650798 223004041719910102 324759908452345634)))) (.seq (.seq (.seq (.w4 147848457687598606 41307717781488946 81277142956312854 77627236799153314) (.w4 104226557673276562 15836332791497954 376966073476516818 156011695773910142)) (.seq (.w4 66791635925799006 333021747540731986 137295692741148974 15844665141170270) (.w4 371900851086240218 223280654594508303 300549770549724046 32159566424120778))) (.seq (.seq (.w4 79965874225970 301251830218952778 40181564413649482 54539979690938190) (.w4 46806719010243014 40887124476232858 41870684915696774 43983607071057410)) (.seq (.w4 137289903177145642 384147473801089362 125012113413711954 81705029163225950) (.seq (.w4 265370522406161322 40473544985354806 105764959242358594 137715710574006662) (.w4 72131173590050554 325041430693480474 66789728680347170 147845214803795242)))))) (.seq (.seq (.seq (.seq (.w4 92537301709161778 40886737929176218 41026234205799558 342345209626036486) (.w4 156011695773911954 363184786402119774 255791885117925706 58484576272059558)) (.seq (.w4 64109956842983930 122098466469776270 224974688520841258 177542182232328714) (.w4 317298141721732618 137432899790767954 75929857153896554 47500162931427910))) (.seq (.seq (.w4 77617968259073406 104226557673276562 127590230665402066 376977085810278850) (.w4 247740030794666322 113937779655908094 98871347647942470 75234845813710594)) (.seq (.w4 41450194735146086 42012255627707542 41168084339197094 11470588603597966) (.w4 40473531993752026 307303396262352594 147856428988566926 342345209626036486)))) (.seq (.seq (.seq (.w4 147427280164038178 234791129607121574 145875327950848826 16685374812259086) (.w4 289821716642071678 57354003561907722 47503414499681722 40744750612939962)) (.seq (.w4 344456280541562802 205548353764264094 147426550235991870 245632472969718438) (.w4 180214360282045342 339811483850965790 386258115108078274 157418082800963406))) (.seq (.seq (.w4 77621331499488182 104226557673276562 16677742424690218 205548336897131158) (.w4 101267488733859646 384147473589407118 633444502841674 340240439415084006)) (.seq (.w4 98871171631753018 75227449878849174 98447855537297674 344457118059529370) (.seq (.w4 205548353764264094 137298797966462506 147849230852493650 304064612793387270) (.w4 384147490906247558 342345218216233422 54398515161704778 3591999262103746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 501126050414682 261568664460661006 376965712693889938 40465294240320466) (.w4 147427280151320274 247733287714761382 26815991480255558 101120007813014974)) (.seq (.w4 74381762228719074 133637132229346722 157984713492343522 190497470048045358) (.w4 147989980982485534 41307717750294326 81277177317099982 104226557673800866))) (.seq (.seq (.w4 106468259995389482 40473531993752026 147427280151320274 101267488733866662) (.w4 137823000122173770 104927277499876046 41450194790852106 41026234205799574)) (.seq (.w4 16678627438300886 376977060031043282 371910536229491026 79034074437899) (.w4 27522599524700454 74528482526302030 303081408990743438 284927123302717706)))) (.seq (.seq (.seq (.w4 40467841235492762 41449172585874070 41870684915696790 11470588603606530) (.w4 101267488392423898 147427280151320274 363184438508989094 13863306407220519)) (.seq (.w4 27803580312387594 22307637387657998 137295692727779654 383310272786272594) (.w4 247318879194654806 24845082628001874 125054056854654634 315753989120134982))) (.seq (.seq (.w4 95492591473068814 259735113121466434 60316470004747174 147989981009349574) (.w4 97181415443203210 40183097777389894 15836861122416462 41307717791846218)) (.seq (.w4 344456271951366406 88314025964275870 205557549289899178 384147473589407550) (.seq (.w4 249002072574864014 352194002623374 71560626373398 211975971734286) (.w4 22307637387658002 137295692818744438 383310272786272594 230747630179035466)))))) (.seq (.seq (.seq (.seq (.w4 201607321942957846 228065106330583906 22307637387658002 105212372987088598) (.w4 40182823098851750 147989195184344910 41307717791844334 81277177317099982)) (.seq (.w4 77627236799153314 127588980740261010 376971635370164674 137714177218124026) (.w4 383303310634849574 74426296776724574 98450080109896537 41731145679439002))) (.seq (.seq (.w4 41168084339197086 383302739595166862 384147473458859562 267052860153106770) (.w4 301813616222740474 254814656765822866 95492591473074958 254674202794725078)) (.seq (.w4 150942796973680162 97181415543083114 42574350838990258 77617968259073406) (.w4 205557549289112722 224980379220643370 137714177207634750 383303310634849574)))) (.seq (.seq (.seq (.w4 74382878952329310 36212492042840146 31877902286782486 125050174011933670) (.w4 315747808685920070 95636313874303758 40181323996537498 157842893887446546)) (.seq (.w4 254673764738077066 83389231835848610 224974688502483454 147989980963078470) (.w4 41307717790664502 342345218216233422 127590230665402066 376977085810278850))) (.seq (.seq (.w4 11516639462363474 137574371902302405 99994696501494478 137720525213862890) (.w4 89866532344899010 40886944135325290 41870684915696774 10633696988562658)) (.seq (.w4 11473470583016846 342345201035838770 137295692705107498 376977060260941918) (.seq (.w4 88640516801237330 25268841182075797 245097812875215418 284230548391925962) (.w4 366728550994483150 0 0 0))))))))
def a21 : List (Nat × Nat) := [(112,75871537397807),(1872,3164365417334809499593359669567505),(202,345745662206132669651430915444857054044164),(2262,9335110923084223856712),(81,702637413407195153),(629,1085453281364918344),(2605,5792625555398291103005932321623256011769145648773582774401058551963403770775063324351793415180635761265082533605214653618663854237261840)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147990075441490101 77619729225942786 43983645572531346 122090095662925646) (.w4 41448618499970274 23295320764253334 156011695773919706 371910510680150110)) (.seq (.w4 21429523839526998 202180098734230494 137862705805854802 270708750227145394) (.w4 344458007139782358 10626932392134814 46798580160204174 376966073415304346))) (.seq (.seq (.w4 147427280151320274 371903630141762214 275923427863799890 113933810905715754) (.w4 104077629767097766 60030880491048782 40464268009872910 88314756208198294)) (.seq (.w4 43983645573317802 188099379080928554 41307717743742014 147426708984237610) (.w4 156019010268768934 23338322196375882 137580517967993749 184438172946992294)))) (.seq (.seq (.seq (.w4 87338226863121442 41026234205800638 188099379080928554 24418635059627314) (.w4 63124128792383190 205550995169281178 384147473589407550 363184176505367182)) (.seq (.w4 113927127941162655 125051853533942522 27515104748050018 260164687087730690) (.w4 304072592901737406 22307637118576286 169810519390883662 23296257032128834))) (.seq (.seq (.w4 122090095500791618 43986205396114730 147996973086215230 41307717743740674) (.w4 342345218216233422 127590230665402066 156019229092413890 377011896721287250)) (.seq (.w4 268741960103038013 342628651937500886 310123961333911374 80714962059465706) (.seq (.w4 63124957885172218 41450014342973238 41026234205799574 383302739467773442) (.w4 384147473458859562 137476425265254738 324056955432279945 137581677661458090)))))) (.seq (.seq (.seq (.seq (.w4 147847027269379686 40885977740284014 42012255608439942 205550282487039142) (.w4 44122802653433558 15836860883995122 365998410695386658 150951412549487518)) (.seq (.w4 54114816293931166 41449855698929990 156011695901312150 137441880629521038) (.w4 187367337667136454 210483412930987846 27236180869318002 137864157404528970))) (.seq (.seq (.w4 285066976312764006 342630833648899766 87329537957891014 40885750087878138) (.w4 41026234205799558 101261106174299026 307304499897106906 41589201342500970)) (.seq (.w4 54119420584985214 342345201035838930 205558605853952326 384147473589407550) (.w4 345908649801624206 27666085524479169 132092249714401358 101693609383233954)))) (.seq (.seq (.seq (.w4 50039991871021410 133640800358703838 122099149259740494 53834754371948650) (.w4 40885689957155994 41589201342497926 15836860924896770 376967911663930194)) (.seq (.w4 205548336561589054 384147473589407550 363184438280006286 271414533486323303) (.w4 113937732222521654 55103363200391694 204568525828594230 29063242716349446))) (.seq (.seq (.w4 211129952305698 27655777943617538 22448370484445966 87330392821141206) (.w4 41307717791844542 344456280541563342 376967911637585450 383302739467764862)) (.seq (.w4 157566100180242242 147427125723728806 41168084163701414 363184438470837390) (.seq (.w4 300131857336535975 175149700547288810 137859278423394306 147988202808478630) (.w4 41307717748983554 342345183855445586 83529045825883690 11052086887000538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 156011695773918822 363325523890475102 145178223717886034 34556626339176326) (.w4 28641030251283298 70375187094510 27515022960566254 199358730347682054)) (.seq (.w4 16680641607831374 205547438935575522 384147473589407550 363184438249990798) (.w4 302524394638579235 133631780711376062 368946502037477666 303083002420988862))) (.seq (.seq (.w4 11056588094906818 52429230892583766 41307717766678326 342345218216233422) (.w4 83529045825883690 205547610790898138 384147473589407550 363184176287001230)) (.seq (.w4 300132720624961519 65516494396926114 24424197092741654 99575009325421774) (.w4 133634452263078890 316313679422235358 63125279735883566 41450194731599314)))) (.seq (.seq (.seq (.w4 40744750619886742 81277177317099982 77627236799153314 127588980740261010) (.w4 101263171975840194 383302739467764186 71428478033792834 376977085810282834)) (.seq (.w4 274624795195942994 277748910305254402 99572595777146694 263680482933547354) (.w4 40181323933094266 187402422162887190 150944192575120218 41448790254751854))) (.seq (.seq (.w4 40885977725731990 41168084339197062 127581713936221326 83529045906096578) (.w4 72975134471815642 11059396972318538 137295693019024782 383310272786272594)) (.seq (.w4 302067553158244434 363175835373602630 302377601343201675 277187686878350502) (.seq (.w4 26952068686218030 40189772189213022 105775481932811150 303087778424754566) (.w4 284923382626853314 71428478294494606 52429230664778202 94506484042106678)))))) (.seq (.seq (.seq (.seq (.w4 42012835403990154 205550282485073062 15836861184806718 376966709177290846) (.w4 16723660033305254 81701928231178053 265370522424773546 41731145778668086)) (.seq (.w4 65796122375423134 351072836587167018 77619127943503318 40464577003455634) (.w4 24281410844823370 376975153004875478 16680757652163982 342345201035838770))) (.seq (.seq (.w4 137295692705107498 383310272786272594 100525478362032210 48767023706739846) (.w4 223003135358082114 307023643395689870 72697095660834634 320812790783346714)) (.seq (.w4 106468418997132586 101965656863477570 104216593429768666 147856428988569298) (.w4 87329211443384430 47500162931428142 40744750654884446 41026234205808190)))) (.seq (.seq (.seq (.w4 384147473589413378 285455001917401170 317303239670827866 119700800878611238) (.w4 280853376942673174 3880728583023246 384147164490956802 205593369376919746)) (.seq (.w4 287888760991056357 135884057283469078 147434216527433030 342345183855448402) (.w4 305470720638783750 102954079442112318 363184176350430898 136024794983079927))) (.seq (.seq (.w4 342348701753352002 335563041026936638 124064440471717394 12705903902534310) (.w4 103090730996960102 100419970309138518 102256538060791558 101120274390389274)) (.seq (.w4 228910596405401970 146303901295515990 38070678179873434 144753018671793226) (.seq (.w4 3874986209775906 34973792001917270 156012112514188350 71367565185118) (.w4 1372231671423466 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2146,76473192090185933591388298),(975,9261662280),(1460,581884412493287674895531507729),(2045,581899524066032857760215334929),(2254,77077322823471587794731072),(1011,5152289165240356400898951751401502),(90,89464347826474012186542088),(2384,11216124835161333678120),(9,726504112001778604906141105942245223040604766985652981776192991102744881500938885216541276811792144893058532727035235164804383604747)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 353048472387621 31314097612981118 107034001879800334 287888215567178102) (.w4 144612440196585170 6689710324519170 106052928081307166 233037446133780286)) (.seq (.w4 187396512106615929 3030818930363274 63132461193431898 154319916593121714) (.w4 70487175532822 150951412453286378 77621486156976222 280007680629081234))) (.seq (.seq (.w4 363324909480251654 123639853099553295 102248871544170238 195283506450464862) (.w4 25969225744979234 22870557066730110 107313488105118174 279997437121991182)) (.seq (.w4 41307717760651370 342345218216232558 153901123027144722 8796228317292062) (.w4 38211325485187562 156012112514190142 32729366855618654 26118527487639554)))) (.seq (.seq (.seq (.w4 106052859363000330 229335003653802862 205555887394066382 153197169296216074) (.w4 363325175978594110 119698902753247975 384143771290504470 287884805358424402)) (.seq (.w4 80716014186562279 384146571612456806 123607800833708370 156011657060225874) (.w4 198373648751241298 335317625258838538 287883633062118118 77058535983093458))) (.seq (.seq (.w4 342345201035840070 137298742117204078 179341018748496550 119699267596912886) (.w4 384154671920647446 133040897635455314 364725524228674850 148552750723573398)) (.seq (.w4 17105057396099870 335031803768808758 318702054887204834 141515691447224826) (.seq (.w4 67627303136593718 41168084339197874 17244841447064718 157987428066460670) (.w4 102954152359563654 303086966886440750 42012835503871698 41307717786338470)))))) (.seq (.seq (.seq (.seq (.w4 305470720626337282 363325523660581542 65938314749913170 91877478770739446) (.w4 22876402443947721 115481051595086378 102811821183671794 73823948992352010)) (.seq (.w4 123639887173326490 317297011942035226 280005803786045314 157982647752796834) (.w4 383304822617744106 92536880792801390 88314034554471930 344456280541562802))) (.seq (.seq (.w4 342345192445642910 153337911074296146 144471445186618910 70486998323458) (.w4 363184811942027754 221312756439877555 236377337014064818 141797149394928350)) (.seq (.w4 72411471601274818 135885990290858850 41450194709057462 41870684915696790) (.w4 150951412400066570 77621486156976222 39487313029825682 634222817509386)))) (.seq (.seq (.seq (.w4 144612444575564678 383307120149597014 137299897562110542 285462488037402706) (.w4 86768546632371034 40886703711266582 41307717781488774 343472574176628542)) (.seq (.w4 150951412505710970 41168084163694686 383307120461808782 193630683125713222) (.w4 142078349405134781 99293358260428562 255519662740933610 129412271803270694))) (.seq (.seq (.w4 102105265053963646 52426641062174510 342345201035838898 305470720656221726) (.w4 343472574118955858 384147473589407938 363177278540290638 34837825492723798)) (.seq (.w4 103937910183759646 344315998407562986 80714961848177770 136029072552830570) (.seq (.w4 382601096295157526 383301785877028030 92536825031757918 32731913589032090) (.w4 101968500338524162 363184438509765862 174874555458758742 99152680947486658))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185423176554324374 72411471438487282 141515691452601694 92536498527736146) (.w4 154319916593120962 70487175532822 314479264297198058 147994718364698942)) (.seq (.w4 342345218216233422 29484518856923726 258895889204451878 280850323467339698) (.w4 363177278576339598 282812397648776795 99012707982838642 80723517673378794))) (.seq (.seq (.w4 156012005142366714 144468292408248902 303082998271911454 41870684915699822) (.w4 304066554300409346 383307120270846630 10772844287731794 131104171195174098)) (.seq (.w4 238058584708153946 135466062415859658 187535810689175738 89864835663987074) (.w4 383307120407416410 41450156044390738 343333520535520406 153197164993389842)))) (.seq (.seq (.seq (.w4 236934102214316286 17944925266313498 105208460200968210 384145089978376642) (.w4 115303133674540862 234545413229975170 141652975738096502 6978211950559834)) (.seq (.w4 36806128210739930 141942452282657642 175433606587158278 65944419221182266) (.w4 383302868251911010 92536880769861378 77627236798891162 147427280061662354))) (.seq (.seq (.w4 144471445186618910 71466250866946 83255821507699178 147994718364701066) (.w4 342345218216233422 29625260642867790 258895889204451878 363176230597372582)) (.seq (.w4 4574137245870166 131106129528291634 142217480419610314 204150986210618006) (.seq (.w4 284926818352434954 209207966699425978 279860646747903186 102959198980868658) (.w4 157982647704030810 303087778375600446 101965657026798018 52429475521431474)))))) (.seq (.seq (.seq (.seq (.w4 41450014352148278 41870684915696790 5845306752181762 384147164490956802) (.w4 119945641134197566 106056269760891654 106472100039168194 258926555529940294)) (.seq (.w4 242994962423024977 29491936251809102 105208503342400426 16117562951541186) (.w4 384005834121483482 156019203446873990 342345201035840202 70487175532562))) (.seq (.seq (.w4 106479633181909482 42438774897870770 162203075730677806 147845652809586822) (.w4 40744750612940102 177549663786828026 147427125723730298 41026234205809318)) (.seq (.w4 383302198116689410 343332339321344338 339392513192464190 40047707597767654) (.w4 141938303361163698 141804450751650770 200625286355818630 335168581243964930)))) (.seq (.seq (.seq (.w4 384010781876096438 147856428972052246 63122041319264366 41307717790664846) (.w4 40744750653834566 154182619477780030 305470720656212078 60308747571498814)) (.seq (.w4 147427125569981690 41168084163701414 363324909671220366 148975173542516295) (.w4 113058820008389262 255795335231643394 227505321831106678 56095320343651014))) (.seq (.seq (.w4 87329537955009038 49470676746831002 70637217580170 343471680808100330) (.w4 342630223763542966 156019229092417730 342345192445642910 6689710324516682)) (.seq (.w4 137299897562110542 148835731941468242 56085557876166082 87329537962617510) (.seq (.w4 106329883828791378 313215805231145770 374579068092618058 30194558719436406) (.w4 63132460942166962 76669686769584562 0 0))))))))
def a23 : List (Nat × Nat) := [(1155,5192878758361826092555719684628497),(1187,10060657063238227075378848402505756),(652,1228109365533424152015820677232),(492,621558326463299601),(830,6420169575064331091985),(1569,39050616054404008587005611325056786444),(1425,71032656746341899300241425),(2661,17709887738885566472270),(544,168704382892205215206419525215543531703954619799495430532657164718097389167956004180406636738362124381062188306243601)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153897704128055425 71418894160158 342627255877968362 342345192445642910) (.w4 236936060765021730 384147164468677574 76677834577875282 73818481586022797)) (.seq (.w4 87329615198096614 342630223655404698 156019229092417730 342345192445642910) (.w4 171774061347711058 16537370118000090 63120856021276010 154329103528035482))) (.seq (.seq (.w4 70637183242518 116884599444808170 153342038758328818 236932483236430014) (.w4 156011103004855238 310539171806554194 245104835114371882 101127665986502750)) (.seq (.w4 374583311685848222 107312538977108286 147847997868020238 100700338004234350) (.w4 41450194700404146 49470526428742806 40744750654884446 3874977620239934)))) (.seq (.seq (.seq (.w4 106471000454266882 177550823484099058 157560422233479758 384147473584694794) (.w4 342345192445642910 76635159705362182 156009621222135366 363324909480251654)) (.seq (.w4 54401453888801407 305470720628165466 5880551370336934 374581524871978061) (.w4 124769016965431462 282818792616690134 94511590846571294 63123102246838022))) (.seq (.seq (.w4 98447515977320882 42012835404514458 41589201342497958 71418894165566) (.w4 69316462252073450 177550823536789170 147427125723730302 41168084163701414)) (.seq (.w4 633475782739086 153195992551195526 363179211304669198 313214872006010966) (.w4 3455531064427226 144471741547221330 144757171964285206 305470720626338466))))) (.seq (.seq (.seq (.seq (.w4 244577653680450214 289850152438667101 374576263643601218 119986171423818034) (.w4 284926642402166602 5140034681372874 236938723650770502 89581252050752438)) (.seq (.w4 147849230636092358 64952277314113646 47500162931427762 40744750619886974) (.w4 342345192445642910 3880758645166094 384147164490956802 200667557294574398))) (.seq (.seq (.w4 61294296572430473 126177474063177554 16536854691905570 335170458452953962) (.w4 65660251056708086 119560643263799062 77058535983098510 42574350838990646)) (.seq (.w4 154319899412727450 3880758645821702 101269945098240978 314481484796200882) (.w4 147994718364701066 342345218216233422 29484518844209742 200630569025346086)))) (.seq (.seq (.seq (.w4 233881604565445286 159529617466402433 55661769251684822 156012004915349010) (.w4 41449172486259858 153901153267025046 137298742117204078 157980972541749926)) (.seq (.w4 383827985123837770 181203658759537290 71419183436114 55704091951833578) (.w4 69882659163542473 16538353648995850 281126219174969438 77058273921536850))) (.seq (.seq (.w4 40744750622246394 3874977620234258 304066554364231682 157982647674281794) (.w4 45812056381524842 64953492789857086 279998901716190362 314485053946007814)) (.seq (.w4 384147490810831270 342345218216233422 73863080242121978 121106732883055549) (.seq (.w4 22594626935654814 72556405190239410 104079154557684222 159531472827259434) (.w4 73825507919203718 147434216656406034 87330577271165034 40744750653835542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144617959414763782 34414986822488074 314480033285865474 304065866982955598) (.w4 203580966864363330 343191502975209862 156010596113516362 384147490810831270)) (.seq (.w4 102950750523820494 41307717760650490 119805638085256706 116182458259018782) (.w4 77058536108001886 34420763449296026 116884599634984962 200630569025346126))) (.seq (.seq (.w4 363180224916957862 200904489177352799 337703410921318062 113648607876940246) (.w4 54395144478856042 59462888195033946 154323073393427594 8796211453563158)) (.seq (.w4 69316303528460290 304067898513361774 200630539009593738 42012835723808878) (.w4 279441419536499878 156010355662462742 149298374063886598 22874005898603165)))) (.seq (.seq (.seq (.w4 305470720654775326 279441513802836646 343333863938261178 162766081653779103) (.w4 3028942067932982 53836588631130210 153338164483788818 70487175532822)) (.seq (.w4 32300144783466986 102815922898796558 156010596113524250 42012835503874470) (.w4 41449172543931558 236932564839892118 137301143287040942 210050785123271591))) (.seq (.seq (.w4 189366446000248602 235665927136283806 383865659459575654 225675700175569082) (.w4 45812717547365914 344456263361170158 147423771073513630 153197426986389514)) (.seq (.w4 305470720654779934 102951588102474558 88317290383346938 1484974244168874) (.seq (.w4 105208460200837134 280003355841988910 307304495707262230 233840097960599302) (.w4 41731145998733418 363318381320930462 198095003847075922 228909887831609038)))))) (.seq (.seq (.seq (.seq (.w4 144051792554693862 3311138559037434 149252151593994054 117876174415929886) (.w4 156012017922804318 41307717750294326 144749775975155974 154182615182807330)) (.seq (.w4 144471445186618910 12033173508526338 101269945098240370 157841914400148334) (.w4 42012835503874470 492961632683174 304066554299089734 363318016287643206))) (.seq (.seq (.w4 17522462836893778 181206708277019294 117730570475350678 200066931874925454) (.w4 119560093582174454 233838453258788770 157982647705344550 200630569209629614)) (.seq (.w4 147997166457916270 41307717760651602 342345218216233422 144471445186618910) (.w4 23855122530373890 137298742117204946 363315941554989734 151791030255855698)))) (.seq (.seq (.seq (.w4 141940670019473634 177547653888676222 150944192602383882 41450194788100750) (.w4 40744750612939926 41026234205808190 137293919014168066 72421160913144786)) (.seq (.w4 106195060423895122 278737826453986786 287459530531344134 383302069353128386) (.w4 60870563734294638 144477479343162522 137294125170626814 72421160913144786))) (.seq (.seq (.w4 282639066731184586 99293830856246970 346432639915072606 89589867755934646) (.w4 147434216536214470 49470792817774702 41168084056343690 44124451870016654)) (.seq (.w4 101976033601325066 342345201035838930 243549750886901842 148697782919962962) (.seq (.w4 262976503395325610 304072116160368826 83533422668350846 10770805302037230) (.w4 187825291453074266 147856428928147406 97180835729969262 60905408697272002))))))))
def a24 : List (Nat × Nat) := [(830,702637413407129617),(432,474677504094734951562710170084466028320356204529764074431079892370430088765091150852851326984)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 41589201342498497 343333799533291010 305470720654770286 44124314402360126) (.w4 144757171965078182 269971546022940478 136171412018632554 208080391751533550)) (.seq (.w4 157558893155782438 342635987681614490 87332110643301318 144609021306407070) (.w4 154182619477643518 83528191211799550 113655630173244250 3874165902606642))) (.seq (.seq (.w4 52428904437448706 135892492553487514 383307120199674534 363318587225083130) (.w4 34699205210384466 133355957868233542 154046460589968302 16114771087533254)) (.seq (.w4 60872848638153946 156019203446873990 342345201035838930 70487175532562) (.w4 69324936256102890 23540203912760570 235676630204088818 135323426534659102)))) (.seq (.seq (.seq (.w4 333910169052712374 153056693792870414 305470720654770854 102810945099204530) (.w4 236932959719204378 382739789420894758 44125701869340990 157841914634898318)) (.seq (.w4 42012835503874470 284925027398648998 60875198141896506 41448790304818946) (.w4 101272346303726742 141980024879911250 156011292024311233 384152296692450258))) (.seq (.seq (.w4 115766692500114887 9366307917202054 181206940234875142 41448790341266062) (.w4 343333511945585814 384152296692450258 29343777068751438 135787575181777446)) (.seq (.w4 383580670921343645 135745446032120362 150665711249989510 104079704287939406) (.w4 235535867191568630 157982647580432974 343191575920056122 65663597050667430))))) (.seq (.seq (.seq (.seq (.w4 147989968051312302 64951950810091858 41307717742824138 342345218216233422) (.w4 144471445186613266 71096883679490 69316303371837930 384146541477301074)) (.seq (.w4 363184176215690094 131801721045549735 124770726543429222 136169973358857074) (.w4 75227204966098238 41870684933269830 153906955530340098 305470720656212946))) (.seq (.seq (.w4 102951588102475582 41307717748987214 89582647673816294 157420298883368626) (.w4 41168084155704842 346428602818036878 384146541486608578 383303310529203990)) (.seq (.w4 176277725674448978 227505322075819622 42014656490184586 40885977740280998) (.w4 89589601468875910 150946374419023538 41026234205802590 343332339321340114)))) (.seq (.seq (.seq (.w4 144619114704607786 137294090810232842 41448790374682318 83529046129968278) (.w4 383302696377068198 363173816843177210 311243666702837846 208085030230100942)) (.seq (.w4 148278289145334642 343480412583693290 106048431278597642 89019126549254338) (.w4 41026234205801138 137298742117204946 191897423010401234 342345201035838930))) (.seq (.seq (.w4 54125287463650534 156019203207532310 204608207198031098 32441114299794481) (.w4 211889465043526022 202317954300582478 304072927909184910 54119420584728246)) (.seq (.w4 87329211537498654 47500162931426810 41731145678914698 38211153972757662) (.seq (.w4 101264812896747522 83529045906098098 156019203207532310 363184438260869798) (.w4 131801188293313375 218075910160714638 103092110955194002 107174378599552890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41307717760648962 144471445186618882 71419006226690 44123317969953258) (.w4 101269318128831738 60870804464929266 343330028668518602 23859765371667482)) (.seq (.w4 363177278540290638 75516379604691030 222161411877309390 282819196284633818) (.w4 75929857129515550 42011907691578522 69317622117762214 283940973251201902))) (.seq (.seq (.w4 60870804247744530 30337456618799306 31736322979079710 144612444455770638) (.w4 23859765371670334 103096559285282898 72980434507992042 41307717758947106)) (.seq (.w4 342345183855445318 106472099965894658 83529556953335730 116894181444751126) (.w4 150951438212203358 363325549439816018 228491118827645010 62138747233438558)))) (.seq (.seq (.seq (.w4 72973356294542194 234680717462929758 156010742183167666 342345201035839234) (.w4 153338168769712418 305470720634851614 384146541477302078 363173816754572142)) (.seq (.w4 300126161059293270 9218591223382150 181206781421224582 71418998228434) (.w4 135884594134721002 144757171978840718 157989090032556622 88317290383348102))) (.seq (.seq (.w4 60872105521251498 342345201035839286 352146610397090 304066554299089730) (.w4 343329315801465722 23855930101927742 228883006946349394 228494547237011954)) (.seq (.w4 302096826258625562 6966924697341730 153338203129581262 144617959414763806) (.seq (.w4 12037726173990922 305470720654770546 279437850164399058 368946502072468134) (.w4 147994718364701066 102950750523820494 41307717760648898 101261548702475778)))))) (.seq (.seq (.seq (.seq (.w4 29484518854431058 31323370533886502 284969317133396646 349946885185278489) (.w4 304072593069119306 135884594098406266 101965656842371750 147997166443367674)) (.seq (.w4 41307717748986194 342345218216233422 3880758645821730 384147164490956802) (.w4 285630088063985746 156019229312093958 103090722443995218 228910089611837802))) (.seq (.seq (.w4 235670969437198418 154182627973726586 12037726165869842 305470720638779762) (.w4 41307717742831198 14995322261022210 9227017923663518 234680721758028058)) (.seq (.w4 343329319873351938 236932495936397098 282260756276642526 280844774139691118) (.w4 9264573360843406 112100826215032389 9220498124511174 41307717781489410)))) (.seq (.seq (.seq (.w4 150951412505709042 41168084163694686 285489115741357198 137289538265091014) (.w4 383307120238075854 115299470067444390 346429178129098522 34132115934740926)) (.seq (.w4 244391660188145486 203723959001353170 222157245662953754 285486212053140350) (.w4 150944192739613198 153197169298968670 32731943758926102 280710242751284178))) (.seq (.seq (.w4 102113790231777298 282260730501606054 363184176286859374 102249060408791327) (.w4 18648290594063442 235676630204091274 41026234182336710 144471445186618910)) (.seq (.w4 45820598851670270 156017953388299418 29343777096270106 153338168646637946) (.seq (.w4 15134109784932766 144757073113186318 286475347550733022 14612597937736534) (.w4 83108405484134993 141796869997136382 147989981225749614 126208269120776870))))))))
def a25 : List (Nat × Nat) := [(881,628949708113288994165979947038),(27,75871537332241),(1095,8670839005038345044032),(103,56329951287005602865802147817071042576),(896,50060746577708732916570143500542635752258328133648)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 71847748416900609 99862758236989522 126173681869851770 103090723696476574) (.seq (.w4 493043065623474 235524601257984838 154187197868087886 345589645323862750) (.w4 156019203446868822 41307717742824138 17250820031063554 282260756294336514))) (.seq (.w4 363324909480247406 383306853959241747 192040079464304978 121107823612726050) (.seq (.w4 235667572396854722 262692236521183182 203017132043341030 53834754680102454) (.w4 153197426986389514 282258355123192894 60308747568090942 342630223763542966)))) (.seq (.seq (.w4 254947212176984222 156012112514188722 63132486830854238 363183536247342234) (.seq (.w4 143770084280215882 141797016223290238 212309044786175882 111960320687408354) (.w4 63125279823178382 56929763629663386 144477479342638218 343472574397616382))) (.seq (.w4 384147473589407938 234680721758028626 236932495936262402 363177278704389062) (.seq (.w4 25685289814492487 144329006664453898 175575937433014274 92537615316091738) (.w4 31454839412689394 30620881296628238 51300264155748942 65655964800845490))))) (.seq (.seq (.seq (.w4 153056427583934482 107040358357078030 147427280164038178 3878894586505894) (.seq (.w4 41307717789880126 173705463310394882 108016806307762182 333910168841030710) (.w4 144474030474472102 137294095097204990 88878968886172023 86767794887923934))) (.seq (.w4 43988481719476106 311241172430690678 87332128039570402 40885977771215330) (.seq (.w4 71418879739014 102958086388654570 157422111622760946 147427125723730302) (.w4 41026234205802834 234680721758028626 137293833112193990 204282304789022022)))) (.seq (.seq (.w4 41307717758954150 3874698364790274 234726295993919574 147425940315901049) (.seq (.w4 142190608007113382 384153533817361602 41307717781492050 187291220991354370) (.w4 148841325043455097 223986846160851082 208649041039923398 147987034565450254))) (.seq (.w4 34411314498832818 3878894771175426 106047701173866302 41449116803729906) (.seq (.w4 342629832831075478 156019229092417730 342345192445642910 184407529674713170) (.w4 148833310663050810 71852696414261386 342630219468707502 383303155971589810)))))) (.seq (.seq (.seq (.seq (.w4 156019229092810846 87329537855259786 41168084056867994 144748625203889294) (.seq (.w4 123473050529900626 156019203289588842 342345201035838970 123606469059219262) (.w4 383301352106304618 41448833231819090 144748625012917398 363323075548357354))) (.seq (.w4 42012835723808878 123676837044880550 156010810981289081 150383715493849170) (.seq (.w4 108307506826253994 123499669440238622 97181587349252750 41307717750294718) (.w4 305470720654779906 144748625147923430 363323105564105294 371909896269933222)))) (.seq (.seq (.w4 141653504144215015 130958979623622602 17528974995299102 141512191102618486) (.seq (.w4 13729097061313174 111960801754153158 92537864413850254 343339550389240986) (.w4 153197164993389842 35959495606210814 282260756294336514 29625260642867790))) (.seq (.w4 363177278539504166 22876501315980399 55814120109181834 112101543422008618) (.seq (.w4 156012004988881458 92536326708987042 34420763449296026 282260756294336514) (.w4 105208460394039114 363184438256275262 161500857250382803 346005917832384458))))) (.seq (.seq (.seq (.w4 78745590555021406 342345201035840070 371909896499824942 112239369077951047) (.seq (.w4 234542277883667658 21191078824313330 383582771211602710 6966924652380890) (.w4 97183996783037562 343339550389240986 153197164993389842 305470720656216318))) (.seq (.w4 17951260605622950 105208460200968210 142464880516599614 76775574903789418) (.seq (.w4 234546478382131178 21184163926966770 13729097061313174 77058535972077766) (.w4 343330346273932474 153197164993389842 71466140897534 17951260605620714)))) (.seq (.seq (.w4 105208460200968210 147430535651594046 43982468756866610 111957722192350262) (.seq (.w4 157843305960514282 88317290383348106 41449172487046314 304067761284383894) (.w4 363184811817773142 150383715433949514 92538255151535786 107175014106072018))) (.seq (.w4 314482738977773210 144759594514719142 97181218194526318 88314034554472638) (.seq (.w4 3880728476714154 279410449628604498 135893768381863138 363219356381424270) (.w4 343478862135495957 87365461064354758 0 0)))))))
def a26 : List (Nat × Nat) := [(2458,68007390637181045242970128),(2642,106112133742656),(2580,14758260029815924457502),(620,1846853031392619760941921344964070640319532652074520007900353746165771)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 26 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc13f727ec4fd49fa13f327e44fc49f813ef27da4fb081310221f3035646758b1514fa29c85320a63146227504d5092e108c1bbc2d985aa0b2015b02a685400a7e14f029d853a0a7214e029b82d104da03680670014 else (if page < 2 then 0x289a5130a25944a28925120a239446288a5110a21944228825100a1f943e287a50f0a1d943a287250e0a1b9436286a50d0a199432286250c0a17942e285a50b0a15942a285250a0a139426284a5090a11942228425080a0f941e283a5070a0d941a28325060a0b9416282a504ca09141128205038a06940c else 0x293c5274a4e149b29345264a4c1497292c5240a47948e291a5230a449488290c5214a41947f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c0a37146d28d851aca35146928d05194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a27944e)) else (if page < 4 then 0x29c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b05358a6a94d429a65348a6894cf299c5334a6614cb29945324a6394c6298a5310a6194c1298052fca5f14bd297852eca5d14b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a7294c5294a5214a329445284a50149f else (if page < 5 then 0x2a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a7f94fe29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253c0a7794ed29d853aca7514e929d0539ca7314e5 else 0x2af055dcabb15742ae655c8ab895702ade55b8ab6956b2ad45598ab295642ac6557caaf155d2ab8556caad15592ab0555caaa15512aa0553caa7154d2a98552caa515492a905514aa215432a845500a9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca951529))) else (if page < 9 then (if page < 7 then 0x2b88570cae115c12b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6256c0ad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b385668acc95982b2c5654aca15912b20563cac6958c2b165628ac495882b0e5610ac195822b025600abf957d2af855ecabd1579 else (if page < 8 then 0x2c2a5850b0996122c225838b06960c2c165828b0496082c0e5818b0296042c065808b0095fd2bf857ecafd15f92bec57d4afa15f32be457c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef15dd2bb65768aeb95d62ba65748ae895cf2b9c5734ae595ca2b925720ae395c5 else 0x2cba5970b2d965a2cb25960b2b96562ca65944b28164f2c9c5934b26164b2c945924b2416462c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c425880b0f961e2c3a5870b0d961a2c325860b0b9616)) else (if page < 11 then (if page < 10 then 0x2d585aacb5516a92d505a9cb5316a52d485a8cb5116a02d3e5a78b4e969c2d365a68b4c96982d2e5a54b4a16932d225a3cb46968b2d0e5a14b4216832d0459fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb39166f2cdc59b4b36166a2cd259a0b3396662cca5990b3196622cc25980b2f965e else 0x2df45be0b7b96f62dea5bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b64b6c16d62daa5b50b6996d22da25b34b6616cb2d945b24b6416c72d8c5b14b6116c12d805afcb5f16bd2d765ae4b5c16b72d6c5ad0b5996b12d605abcb5716ad) else (if page < 12 then 0x2e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585ca8b9497282e4e5c94b9217232e445c84b90171f2e3a5c6cb8c97182e2e5c58b8a97142e265c44b87970e2e165c28b8497082e0e5c18b8297042e065c08b8096ff2dfc5bf4b7e16fb else 0x2f285e4cbc8978f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc197822f025e00bbf977e2efa5df0bbd977a2ef05dd4bb997722ee05dbcbb7176d2ed85dacbb517692ed05d9cbb297642ec65d88bb097602ebc5d74bae175b2eb45d64baa97542ea45d44ba8174f2e985d2cba517492e905d1cba31745)))) else (if page < 19 then (if page < 16 then (if page < 14 then 0x2fc85f8cbf117e02fbe5f78bee17db2fb45f64bec17d72fac5f50be997d22fa25f3cbe697c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685ec8bd817ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e64bcc1797 else (if page < 15 then 0x306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181c30366068c0c9818302e6054c091811301e6038c06980c30146024c041807300c6014c02180330046000bfe97fc2ff65fe8bfc97f82fee5fd8bf997f22fe25fc0bf797ee2fd85facbf517e92fd05f9cbf317e5 else 0x31026200c3f987e30fa61f0c3d987830ee61d8c3a987430e661c8c38186f30dc61b4c35986a30d26198c32986430c66188c30986030be6174c2e185b30b46164c2c185630a8614cc29184e3098612cc251848308e6118c22984430866108c209840307e60f8c1e183b307460e4c1c1837306c60d4c1a1833)) else (if page < 17 then 0x319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262dcc5b18b5316862c8c5898b0315a62b0c5598aa3150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993128624cc489890311e6238c46988c31166228c449888310c6214c419882 else (if page < 18 then 0x32206438c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce else 0x32aa6550ca9995232a26540ca7994e3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864c8c98992f325c64b4c96192b325464a4c941926324a6490c91992232426480c8f991e323a6470c8d991a3230645cc8b19153228644cc891911))) else (if page < 22 then (if page < 20 then 0x33426680ccf999e333a6670ccd999a3332665ccca999433266648cc8998d33166628cc41986330a6610cc1998233026600cbf997e32f865eccbd197932f065dccbb197532e865cccb9197132da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab9956 else (if page < 21 then 0x33da67b0cf599ea33d0679ccf319e433c66788cf099e033be6778cee19db33b46764cec19d733ac6754ce999d0339e6738ce699cc33966728ce419c6338a6710ce199c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd899af335c66b4cd599aa335266a0cd399a6334a6690cd199a2 else 0x347268d8d1a9a34346668c8d181a2f345c68b4d161a2a345268a0d139a26344a6890d119a2234426880d0f1a1d3438686cd0c9a18342e6858d0a1a1234226840d079a0e341a6830d059a0a34106818d029a0434066808d009a0033fe67f8cfe99fc33f667e4cfc19f733ec67d4cfa19f233e267c0cf799ee)) else (if page < 24 then (if page < 23 then 0x35026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d351a6934d0699cd331a6534c66988d309a6034be6978d2e9a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6914d221a4334846900d1e1a3a else 0x35b46b64d6c1ad735ac6b54d6a1ad335a26b40d679ace35986b28d641ac435826b00d5f9abd35786aecd5d1ab9356a6ad0d599ab235626ac0d569aab35546aa4d541aa7354c6a94d521aa135406a6cd4d1a9935306a5cd4b1a9535286a44d481a8e351a6a30d459a8a35126a20d439a86350a6a10d419a82) else (if page < 25 then 0x365e6cb8d969b2c36566ca4d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b19362e6c58d8a9b1336246c44d881b0e36166c28d849b08360e6c18d829b0436066c08d801aff35f86be4d7b1af335e26bc0d779aee35da6bb0d751ae935ce6b98d729ae435c66b88d709ae035be6b78d6e9adb else 0x37006dfcdbf1b7d36f86decdbd1b7836ee6dd0db89b7036de6db0db59b6a36d26da0db39b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4436866d08da01b3f367c6cecd9c9b38366a6cd0d991b31))))) else (if page < 39 then (if page < 32 then (if page < 29 then (if page < 27 then 0x37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd79bae375a6eb0dd59baa37526ea0dd31ba537486e8cdd11ba137406e7cdcf1b9d37386e68dcc9b98372e6e54dc99b9237226e40dc71b8d37126e20dc39b8537086e0cdc11b81 else (if page < 28 then 0x38227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dfe9bfc37f66fe8dfc9bf837ee6fd8dfa9bf237e26fc0df71bed37d86facdf51be937d06f9cdf31be537c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea1bd337a46f44de81bcf379c6f34de61bcb else 0x38ce7198e329c6438c47184e2f9c5d38b8716ce2d1c5938b0715ce2b1c5538a67148e289c50389e7138e259c463888710ce209c40387e70f4e1e1c3b387470e0e1b9c36386a70d0e199c30385e70b8e169c2b3850709ce131c253848708ce111c20383c7074e0e1c1a38327060e0b9c16382a7050e099c12)) else (if page < 30 then 0x396c72d4e5a1cb3396472c4e581caf395c72b4e559ca939507298e529ca439467288e501c9d3938726ce4c9c98392e7258e4a9c9439267248e489c90391c7234e461c8b39147220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271d0e391c7138e071bce371c6d38d871ace349c68 else (if page < 31 then 0x3a0a7410e811d0139fe73f8e7e9cfc39f673e8e7c9cf739ec73d4e799cf139e073bce771cec39d673a8e749ce839ce7398e729ce239c27380e6f9cdc39b67368e6c1cd739aa7350e699cd239a27340e679cce399a732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397672e4e5c1cb7 else 0x3ac27580eaf9d5e3aba7570ead9d593ab0755ceab1d553aa8754cea91d513aa0753cea71d4d3a8c7514ea21d433a847504ea01d3a3a6a74d0e999d323a6274c0e971d2d3a5874ace941d273a4c7490e919d223a427478e8d9d1a3a327460e8b9d163a2a744ce881d0f3a1c7434e859d0a3a127420e839d06))) else (if page < 35 then (if page < 33 then 0x3b6276c0ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed19da23b427680ecf9d9e3b3a7670ecd9d9a3b307658eca9d943b267648ec89d903b1e7638ec61d8b3b147624ec39d863b08760cec11d813afe75f8ebe9d7b3af475e0ebb9d763ae875bceb59d6a3ad275a0eb39d663aca7590eb19d62 else (if page < 34 then 0x3c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df23bde77b8ef69dec3bd677a8ef49de83bcc7794ef21de33bc47784ef01ddf3bbc7774eed9dda3bb0775ceeb1dd53ba8774cee91dd13ba07738ee69dcc3b967724ee21dc23b827700edf9dbc3b7676e8edc1db73b6c76d4eda1db2 else 0x3cae7950f299e523ca27940f279e4e3c9a7930f259e473c8c7914f221e433c847904f201e3f3c7478dcf1b1e323c6278c0f169e2c3c50789cf131e253c48788cf111e213c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e03)) else (if page < 37 then (if page < 36 then 0x3d807afcf5f1ebd3d747ae4f5c1eb73d6c7abcf571ead3d587aacf551ea93d507a98f529ea33d427a78f4d1e983d2e7a54f491e913d1e7a38f469e8b3d147a20f429e833cfe79f0f3d9e7a3cf079dcf3b1e733ce479bcf371e6d3cd879acf351e683cce7998f311e613cbe7978f2e9e5c3cb67968f2c9e58 else 0x3e207c3cf859f0a3e127c14f821f033e047c04f7f9efe3dfa7bf0f7d9efa3df27be0f7b9ef63dea7bccf789ef03dde7bb8f769eeb3dd47ba4f741ee73dca7b8cf711ee13dc07b7cf6f1edd3db87b68f6c9ed83dae7b58f699ed23da27b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec1) else (if page < 38 then 0x3eb47d64fac1f523ea27d40fa79f4e3e9a7d30fa59f4a3e927d20fa39f463e8a7d10fa19f423e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f909f203e3e7c78f8e1f1a3e327c60f8b9f163e287c4cf891f11 else 0x3f4e7e98fd29fa43f467e80fcd9f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f0e7e18fc21f833f047e00fbf9f7e3efa7df0fbd9f7a3ef27de0fbb9f763eea7dd0fb99f723ee27dc0fb79f6e3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d78fae9f5c)))) else (if page < 46 then (if page < 42 then (if page < 40 then 0x3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff11fe13fc07f7cfef1fdd3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9c7f34fe61fcb3f947f24fe41fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd71fad3f567ea8fd49fa8 else (if page < 41 then 0x406a80cd0192031406080b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c8055009a012401e8039006a00c40168029004a008400e8019002a004400480050001fff3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee else 0x411482250442087410c820d0412081410081fd03f207d40f681e903ca07840ee81d903aa07440e681c9038a07040c0817d02f205b40b4816502c205740ac815502a205340a48145027a04e409a8131025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036)) else (if page < 44 then (if page < 43 then 0x41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf41868309060a0bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a105320a54148828d05120a14136826904ca098412e825904aa09441248245048208f411c8235046208b else 0x425284a1093a126424a8491091a1224242848108fa11e423a846d08ca116422a8451089a1124222843d087210d4218842d0852108420e8419082a1044206840908020fe41fa83f107da0fa41f283dd07b20f541e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df) else (if page < 45 then 0x42e885cd0b9217142e085bd0b7216d42d885ad0b5216942ce85910b1a16242c285810afa15e42b685690aca15842ae85590aaa15442a685490a8214e429a85310a5a14a429285210a3a146428a85110a1a1424282850109fa13e427a84f109da13a427084dd09b2135426884cd098a12f425c84b5095a12a else 0x4398872d0e421c7438a87090e0a1c0437e86f90dea1b9437086d50d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0c9a1914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bd217942f085dd0bb2175))) else (if page < 49 then (if page < 47 then 0x443e887910ea21c4436886910ca218442e885910aa21444268849108a20f441c8831105a20a4412881d10322054408880d1012201440087fd0ff21fc43f687e90fca1f743ec87d10f9a1f043d687a50f421e643ca87910f0a1df43bc87750ee21db43b487650ec21d743ac87550ea21d143a0873d0e721cd else (if page < 48 then 0x44ca8991131a26244c2898112fa25e44ba897112da25a44b2896112ba25544a8894d129225144a0893d127224d4498892d1252249448e8919122a24444868909120a240447e88f911ea23c447488e511c2237446c88d511a2233446488c5118222f445c88b5116222b445488a51142226444a8889110a220 else 0x45648ac1157a2ad45568aa5153a2a6454a8a91151a2a245428a7914ea29c45368a6914ca297452c8a5514a229345248a45147228c45168a29144a288450e8a19142a28445068a09140a28044fe89f913ea27c44f689e913ca27844ee89d913aa27444e489c5138226f44dc89b5136226b44d489a1133a266)) else (if page < 51 then (if page < 50 then 0x46368c6918ca318462e8c5918aa31446268c49188a30e461a8c29184a307460c8c0d180a2fe45f68be917c22f745ec8bd517a22f345e48bc1177a2ee45da8ba517422e645ca8b91171a2e245c28b7d16f22dc45b68b6916ca2d845ae8b59169a2cc45908b1d16322c4457c8af115da2b9456c8ad515a22b3 else 0x47108e1d1c3238547088e0d1c0a38046fe8df91bea37c46f68de91ba237046d88da91b3236046be8d651ac235646aa8d511a9a34a46928d211a3234546888d0d1a1234146808cfd19f233d46788ced19ca338466e8cd919aa334465a8cb1195a32a46528c9d193232446468c89190a320463e8c7918ea31c) else (if page < 52 then 0x49acac7d5c3a5625450ac092fbac4257b6a0853b9a79e4d58b1cd2c8ae2b5260af61219aa6f555ea3e928c278053cc9125673a5a65668b5151daa3b0475c8ea91d3a3a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c52389 else 0x26935c76b9e56e0a4425d189acd6bba4814fecb225278ab775da2a1ed755ada25850b30d65caed0))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9255 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9255)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 21, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<3349) : wantedMask i=outRhs i := by
  by_cases he0_26 : i<1664
  · by_cases he0_13 : i<832
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := outPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := outPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := outPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := outPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := outPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases he13_19 : i<1216
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
          · have h := outPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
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
      · by_cases he19_22 : i<1408
        · by_cases he19_20 : i<1280
          · have h := outPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · have h := outPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
        · by_cases he22_24 : i<1536
          · by_cases he22_23 : i<1472
            · have h := outPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
          · by_cases he24_25 : i<1600
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
  · by_cases he26_39 : i<2496
    · by_cases he26_32 : i<2048
      · by_cases he26_29 : i<1856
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
        · by_cases he29_30 : i<1920
          · have h := outPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · by_cases he30_31 : i<1984
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := outPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_35 : i<2240
        · by_cases he32_33 : i<2112
          · have h := outPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
        · by_cases he35_37 : i<2368
          · by_cases he35_36 : i<2304
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
    · by_cases he39_46 : i<2944
      · by_cases he39_42 : i<2688
        · by_cases he39_40 : i<2560
          · have h := outPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
      · by_cases he46_49 : i<3136
        · by_cases he46_47 : i<3008
          · have h := outPg46 ⟨i-2944,by omega⟩
            rw [show 2944+(i-2944)=i by omega] at h
            exact h
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
        · by_cases he49_51 : i<3264
          · by_cases he49_50 : i<3200
            · have h := outPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1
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
