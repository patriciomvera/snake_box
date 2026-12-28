import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 41).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x36c0da03640d8035c0d603540d403480d103380cd03180af02b40ab029c0a5028409a0254094024c09202440900228089022008601b8068018c062018405f017805c016804b0128049011c0460114044010c042010404000fc03e00f403c00ec02b00a0024006c01a00640180058014 else 0x68c19e06681990660197065819506501930648191063818d062c186061418305f417c05b816c05ac16a059015f055c151054014f053814d052413c04d813304c813104c012f04b812d04b012b049c1260490122046810c042c10a04241080410103040410003fc0f203bc0e603740dc) else (if page < 3 then 0xa742970a582950a5028d0a2428209c426d09b0267097c25a0964258094c252093c23c08ec23a08e023708d023308c823008bc218084420e082420207fc1fc07ec1f907d81f507cc1f207bc1ed07ac1ea07901e307881e107801cb07281c907201c707181c006fc1be06f41aa06941a4 else (if page < 4 then 0xe2c38a0e243880e1c3860db436a0d9c3660d8c3620d843600d7c35e0d4434f0d3834d0cf833d0cd83350cd03330cc03270c983250c903170c503130c182e10b7c2dc0b6c2d70b582d40b4c2d20b442d00b3c2c00afc2bc0ad82b50ad02ac0aac2aa0aa42a80a9c2a20a842a00a7c29e else 0x11c846911a0451114044f113844d113044b1128449112043b10e843910e043710d843510d043310c843010bc42d10b042b107841b1064416103040b102840910203fb0f603d60f483cf0f383cd0f303c20f043c00ef43bc0ee43b50ed03b30ebc3ad0eb03ab0ea83a90e7839d0e64396))) else (if page < 7 then (if page < 6 then 0x149051a1450511144050f143850d143050b142850914205071418505140c4fe13f44f113b84ed13b04eb13a84e913a04e713984e4138c4d8132c4c513084c113004bf12f84bd12ec4ba12e44b512c84b012bc49a12604961250493124048e122048311f847c11ec47a11e447811d8474 else 0x17745d817545d117405cf17285c9171c5c317085c116d45b416cc5b216c45ad16b05aa16a45a8165c5961650591164058d16285891614582160458015fc57d15ec57915e057715d856a159c565159055f1574552154054f153454014fc53e14f453c14ec53a14e453814dc52f14b0527) else (if page < 8 then 0x19c466a19a46681998665198c660197c65d19686561954654194c652194464f193064b1928649191c645190864118f863318c863118c062f18b862918a062718946241888619186060d183060b181860518005ff17f45fc17ec5fa17e45f817dc5f617d45f417cc5f217b45ec17a85df else (if page < 9 then 0x1c8071f1c7871b1c687181c587151c507131c487111c4070f1c3870c1c2c70a1c247081c1c7061c046ff1bc06ef1bb86ed1ba86e91ba06e71b986e51b8c6df1b306cb1afc6be1af46b91ae06b71ad46b41acc6b21ac46ac1aac6aa1a9c6a61a746951a506921a3868b1a2468319f0674 else 0x1f507d31f487d11f407cc1f2c7ca1f247c81f1c7c61f147c41f0c7c01ef87bd1eec7ba1ee47b41e587951e5078f1e3878a1e247881e187841e0877f1df877b1de47781dd87741dc876a1d907631d8075f1d7875c1d647561d407471d0c7401ce07351cc872e1ca87281c9c7261c94724)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x218085f2160848211884520e483820d883520d082b20a882920a0827209882520908232088821208081f207081b2064818205c81620548132048811204080e203480c202c8091ff87fd1fec7f91fe07f71fd87f31fc87f11fc07ef1fb87ed1fb07eb1fa87e51f787da1f607d71f587d5 else 0x259c9662594964258095b2560950250494024fc93824b892d24b092b24a891e247091b2468919246091724589152450913244890124008fa23e48ed23b08eb23a88e923a08e423688d4234c8d023348cb22f08ba22b48ac22ac8aa22a48a82268897224c890222c88a22108812188861) else (if page < 13 then 0x27b09eb27a09e627949e4278c9e227849e027789dd27709db27649d727589d527509d327489d027389cd27309c327089c126f89bd26e49b626d49b226c09ae26ac9aa26949a0267c99e267499c266c99a26609972654994264c98c260c98025f497c25ec97a25cc97125bc96e25b496c else (if page < 14 then 0x29b8a6c29aca6a29a4a68299ca662994a64298ca622984a60297ca5e2970a5b2968a592960a48291ca452910a422900a3e28f0a3a28dca3328c8a3128c0a2f28b8a2c28a8a2928a0a262890a212880a1e2874a122840a0f2838a0d2830a08281ca04280ca0127e89f927e09f627d49ed else 0x33b0cce3308cc032f8cbc325cc953234c7b31bcc593144c3f2f9cbcd2e74b7b2d64b392cd4b2d2c98b1a2c58b112be4af02bb8ae42b88ae02b78adc2b68ad62b50acf2b24ac62b04ab12a3ca8e2a34a8c2a2ca8a2a1ca862a14a842a0ca8129fca7e29f4a7929e0a7329c8a7129c0a6f))) else (if page < 17 then (if page < 16 then 0x3960e563950e523910e423900e3e38e4e3738ace273894e1f3874e133844e0f3834e0b3814df737d4df337c4def37a0de3377cdd83744dc5370cda93680d9e3650d923640d8e3630d863610d7c35e0d7035a4d5d3568d3734d4d2b34a4d25348cd1d346cd163448d0d3424d0133e8cee else 0x40e103040b902c409101d404500d40250013fe8fee3fb0fe53f88fd43f20fc63ebcfa83e70f993d34f493d00f393cb4f2b3c98f043bf4ef13bbced43ad8eb43ac8eae3aa8ea83a98ea23a78e9c3a68e983a50e903a38e8d3a30e8a3a20e843a00e7e39f0e7a39e0e6e39b0e6a39a0e5a) else (if page < 18 then 0x4525143450513f44ed13344c512f44b512644911234465117445910d442910844190fe43f50f243c10e643910dc436d0da43450cf43350c843190c5430d0c142f50ba42e10b442cd0b042b90ad42b10aa42a50a742990a542890a14281092420507f41e906d41ad066416d03d40f103b else (if page < 19 then 0x4979258493d24e4929246490524048fd23848dd236487d21d4871210483d20d482d20847f91fc47e91ee47b11eb477d1dd476d1d1473d1ce47151c347091b846dd1b646d51b346bd1a746951a34665197465918b462518845ed17a45e517545b116b45a915e457115a454114f453514b else 0x4de53714dc136f4db536a4d913624d813574d513524d393464d153444cfd3394cdd3354cc132a4ca13254c8931e4c753144c493064c112f84bdd2f64bbd2e84b952e34b752d54b512d24b2d2c44b092b94ac92b04a9d2a24a852964a512934a352834a0927c49cd27249b926a498925f))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x510d44150f543c50ed43950dd43450cd42a50a54275099425508d4225085420507d41c506d41a5065418505d4155051410503940d503140b502940950213ff4fed3fa4fd53f44fcd3f24fbd3ed4ebd3ac4ea13a44e8939d4e7139b4e5d3944e493904e353884e1d3854e113824df537b else 0x53454d0533d4cd53314ca531d4bc52dd4b652d54b452a54a752994a552914a352894a1528149e527149a526549752594955249491523d48e522d48a5225488521d485520547e51f547151b146951a14665195464518d4625185460515d45551514535149451513d44e513544c512d447) else (if page < 23 then 0x54ed53a54e553354c552e54b552b5495524548d5225485520547d51d5465518545951554515135449511544150f543950b54295095421507541950254054fe53f54fc53e14f753d94f553d14f353c54ef53b54ec53ad4ea53a54e8539d4e653914e353894dd53714db53654d8535d4d2 else (if page < 24 then 0x598565f597165b59616565955647590163d58e1629586160957ed5f957cd5f157ad5e957995e257855db575d5cd57315cb57095bf56f55b756d15ae569159f567159b5669596564558c562d58255fd57c55e957455cd57055a9564558155d556d55a554d54d55255465511541550153e else 0x5e617965e497905e2d7885e1d7785d9d7645d617565d1973c5ce17355cb97275c957235c897215c817155c397085c1d7055c096fb5be16f35bb16e95b816dd5b516ce5b2d6b45ac56ad5aad6a75a956a35a8569f5a7969d5a716945a4d6905a296845a0568059e567259c166a59a5663))) else (if page < 27 then (if page < 26 then 0x63a18da63598a3626d8976259893624188e621588361f987d61f187b61e987961d587161b98646189861617185a6159855615184b6125848611d846611184260fd83d60e583860dd83260a582560718196041807600d8015fdd7f45fc57e75f957d15f397c05edd7b65ec97ab5e69799 else 0x67dd9f567cd9f167b99e967a19e767999e567919df67799db67699d767399ca67059bb66959a4668999c666d996665599366499906639982660197d65f197365b596a65a596765999616559954654d9516525946650193e64e193264c1925648991d6461917644d90d64098fe63e18ea) else (if page < 28 then 0x6a39a8c6a25a866a15a836a01a7e69eda7a69e5a7669d5a7469cda6e69b5a6b69a5a68699da666991a636989a606979a5d6969a556951a526941a4f6939a4d692da4a6925a4568f5a3a68e5a3768d1a3368c5a2b68a9a256881a1f6865a18684da0f680da0268059fe67f59fa67e59f8 else (if page < 29 then 0x6db5b6b6da1b606d7db5e6d75b5c6d59b526d45b4a6d25b456d01b3d6cd9b2f6cb9b266c5db136c45b0c6c2db046c09afa6be1af56bb5add6b6dada6b35aca6b0dac16afdabe6af5abb6ae9ab66ac9ab16abdaad6ab1aa46a8daa16a81a9e6a75a9c6a6da956a51a936a49a916a41a8f else 0x71adc6a71a5c68719dc657191c637189c5b7165c547135c4c7121c477119c457111c437109c4070f9c3d70f1c3b70e1c3670c5c2f70b1c227085c207075bfa6fd1bf26fbdbec6f99be56f89bd96f61bcd6f2dbc76f19bb56ec9bab6e95ba36e71b9a6e65b986e45b8a6e25b886e09b7e)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x74edd3774d9d3274c5d2f74b5d207479d177445d10743dd0d7425d0373f9cfc73edcf973d9cf373c9cf073bdcee73a9ce973a1ce57365cd67355cd37349cd17329cc9731dcc57301cbc72edcba72e5cb872c1cae72adcaa72a1ca6728dca27285c99722dc887211c7a71ddc7671c5c6f else 0x79a9e667989e617981e5e7975e5c7969e527939e4d7929e48791de4678fde3d78c5e2e78b5e24788de1e7875e167851e127819e0577fddfc77e9dee77addea7791de27761dd67755dd2772ddbc76eddb976dddad7699da4768dd9275e9d7775c1d6d75b1d667589d4c7529d497521d42) else (if page < 33 then 0x7c99f257c89f217c81f1f7c79f1c7c65f157c3df0d7c1df067c11f027bf9eef7bb5eec7badeea7ba5ee87b91ee37b89ee07b75edc7b69ed77b55ed47b3decc7b1dec17afdebc7aedeb27ac1eae7ab5ea87a9dea07a6de997a35e8c7a15e847a09e8079f9e7c79ede7579d1e7379bde6e else (if page < 34 then 0x7fd9ff57fd1ff37fc5ff07fb9fec7fadfe97fa1fe77f99fe17f71fd97f59fd47f4dfd07f39fcd7f2dfc97f09fb57ed1faf7eadf997e61f927e3df8d7e21f867e0df7f7df9f6c7dadf5c7d69f577d59f557d51f537d2df497d1df447d09f3e7cf1f397cd9f337cc9f2e7cb5f2c7ca1f27 else 0x828209c825e0928236089822208381fe07681d607381c606f81b606c81ae06a81a606781920628186060817e05e817605c816a05981620578156052814604d813204b812a048811e044810e042810203f80f203a80d603480ce03280a6025808a01b80560138045fff7ff5ffa7fe5ff8))) else (if page < 37 then (if page < 36 then 0x863e18185da17585ce163858215c856e1588556153854a14d8532146850e142850613f84f213484ce12e84b212b84a21268496120847e11e8476113844210e842e10683fe0ea83a20e4838e0df83760da835e0d4834a0cc832e0ca831e0bb82ea0b482ce0b282c20af82ba0ac82a20a6 else 0x890e242890624088f623c88ee23a88e223488ce23288c623088b622a88a62268896224888a221888221f887621c886e219885a2148846208880a20087fe1fd87ee1f587d21ed87ae1e4878a1df87721da875e1ce87321c9871e1c6870e1c187021af86b21aa86a21a786661968656192) else (if page < 38 then 0x8b2e2c78b1a2c58b0e2c28b062c08afe2be8af62ba8ade2b58ad22b18ac22af8aba2ad8aae2aa8aa62a88a9e2a68a962a48a8e2a18a7629c8a6e2988a5e2968a562928a3e2898a1e28389fe27c89e627889d627489ce26d89a62688996264898e262897a25d8972256895224f8936245 else (if page < 39 then 0x8d9e3608d7a35c8d6a3588d563538d4a3508d3e34c8d2e34a8d1e3468d123438d063408ce23298ca231f8c7631a8c623178c5a3118c3e30b8c2a3088c1e3068c123018bf22f98be22f48bce2f18bba2ec8baa2e98ba22e68b962e38b8a2e18b7a2db8b6a2d98b622d78b5a2d58b522cd else 0x8fca3f18fb638b8e2a3898e223868e163848e0e3818e0237f8dfa37c8dea3798de23778dca3718db236b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2520 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 24, refAt (2496+i.val)<9203 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2520) : refAt i<9203 := by
  by_cases he0_20 : i<1280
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
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := inPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := inPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · by_cases he23_24 : i<1536
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := inPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := inPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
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
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := inPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4149, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2520) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4149, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 218922856446105213 330667412842424014 274649606136735578 354311297996361378) (.w4 324477407031525494 152218402055722506 291678700427746962 105212029419196474)) (.seq (.w4 126885151577803650 201185903954692822 154751509413171506 354352353630949074) (.w4 127022418756444869 351360681195150478 92114853155380970 75934788047539670))) (.seq (.seq (.w4 79729807990654918 201192784492825282 154745595314644350 198660866977765870) (.w4 126456707388476950 152218402055726882 291372599243253502 39204313578805582)) (.seq (.w4 153474241821738006 281552541682565122 242142733623040234 264383611960104654) (.w4 100983011302251822 54959683656813294 79730997712063866 55241137120807618)))) (.seq (.seq (.seq (.w4 275363201928601366 126880903988451822 122656580254109754 8098051487110238) (.w4 152210056886947650 210899045501541883 126314440684930494 47077607102685178)) (.seq (.w4 235527118127039142 351845868835082 40325201082787106 127157508324918382) (.w4 334751338216367406 194575524152543334 146159753754908166 185005069996854994))) (.seq (.seq (.w4 270009516491999226 354310889817581326 348687845819492178 281519703728531034) (.w4 97319975434653198 295346512134210538 192745868083797802 79878640602943718)) (.seq (.w4 54959683639380930 149395796769572434 233557725275032234 331544110008830198) (.seq (.w4 291405561770738665 86065098646724810 234545460364644542 137430404349362854) (.w4 349386571497573894 39900506074192390 150247935370658558 152214781373516098)))))) (.seq (.seq (.seq (.seq (.w4 198378412759384294 185003888951497862 313353656592270643 281553366497689602) (.w4 97745258908159166 55243349158464450 96907903609407002 43699907153431230)) (.seq (.w4 133493379835564298 351775815374802334 295338807013876742 184864337017503974) (.w4 354169821818721374 139692598158888770 41131960443938558 43418509488357858))) (.seq (.seq (.w4 39900338697345730 83391521283833858 198517415042423254 71852133654138938) (.w4 152211788019468534 360929758324431 224405927340082198 242142776581496642)) (.seq (.w4 210056922821761582 98590302215544110 54678217274362078 96619251482035754) (.w4 46805881519540934 257207877039883346 233562101874500278 146159753754775030)))) (.seq (.seq (.seq (.w4 354169632630181586 8098051487110238 351775815374808866 348681321765867394) (.w4 345450883400803334 234399706648190459 261568643099730634 98448954861488642)) (.seq (.w4 271415224959699918 54678217231762986 55663349585878234 275359035883718158) (.w4 128849029741746670 347272674410336522 234371386543639042 52855209861776154))) (.seq (.seq (.w4 40190759915553542 127867230334029342 122656794996315546 80715142160131922) (.w4 324474473568872206 153483153886744806 198520984242951686 345450883395167926)) (.seq (.w4 23125675135931530 46514467941587634 234405221386223618 126457093750719110) (.seq (.w4 185005070053741666 12877684460782887 52427353669832450 90147955739265698) (.w4 195705391669154022 96767230285256118 127157736004722210 133493379835568330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 354169632630181386 80715142160127070 324474473568872206 153483153886744806) (.w4 198520984242951686 345450883395167926 46417728384996490 149397429055987233)) (.seq (.w4 46376865762444058 43700186555030746 91693289155006730 71848951220604434) (.w4 198516281383790350 122657181749939734 185005070024386386 352481302348506966))) (.seq (.seq (.w4 270050774194392898 153478133147575549 5851053450395798 70383787770990) (.w4 198517354833183030 3874951842827798 349355800008920738 47219053164041766)) (.seq (.w4 492604868860494 12455656420212742 30057901559710042 185005022822864390) (.w4 97745812958780635 153484395142776982 187677999899548890 234546194909954850)))) (.seq (.seq (.seq (.w4 38914033971963134 349807049669938718 198373297392257014 183314652495416854) (.w4 139682204325581918 354487219647221570 303086910747255409 100004089671911026)) (.seq (.w4 80857761054133694 5569878180335870 8092730160775174 331088963604910334) (.w4 333235450926534046 327574430689337285 96767165909501466 28221751302623382))) (.seq (.seq (.w4 333203161463066126 257207864002675058 126880899726255962 122656653268559542) (.w4 184864289615325010 139682204483261578 153054486173132578 345450883400801786)) (.seq (.w4 6694463848948742 71709772679807086 183316632455415802 100002547802088019) (.seq (.w4 308962534545623290 188662479487438386 352195725788381986 211271807206514) (.w4 127156692243784958 13028897394598050 309138455312531566 92258025817310298)))))) (.seq (.seq (.seq (.seq (.w4 80864504053303854 324477407152902398 348680999498225158 152218402055721018) (.w4 185005070053479514 352481302348506966 270050774194392898 218215865895684313)) (.seq (.w4 188663286921235466 233554229182539266 133493968213446134 111256374677966722) (.w4 107315275013098182 259876331435659530 126594232056484030 343892256925488670))) (.seq (.seq (.w4 10494368193124874 146166698532208794 183456910595919262 203577024038900834) (.w4 270011088562493030 38917796099985154 198380246698632918 153054486167879790)) (.seq (.w4 354310889756501774 351215047522586434 150774461082314330 308852285899219538) (.seq (.w4 354311272266408966 308894144892178306 96056980173032141 195560712339660486) (.w4 102112312935522506 198376617514438174 122656653468962326 184864289586358098))))) (.seq (.seq (.seq (.w4 139682204483261578 351220944315950882 308856658280256790 277470123774485075) (.w4 54678268830877374 79452211494323738 194576859978205398 80716727112636910)) (.seq (.w4 60590248460459727 96899618359675562 210761048210081314 123781084460162766) (.w4 122656795180341742 345450883400804178 189931384816211038 203723662827919002))) (.seq (.seq (.w4 281378858851442170 28227416414161922 10485104162180634 80864503935336602) (.w4 13028897251593758 309133915736965230 348683181458921966 152218402055720658)) (.seq (.w4 354312272839906394 137440914254659814 203582573291447898 270011088562493030) (.seq (.w4 195703935710372426 211886681872864694 271415199134453042 43702853483434158) (.w4 133496635246453430 46418995184602946 0 0))))))))
def a0 : List (Nat × Nat) := [(2517,4564047289324905872546908248473604),(2098,11327908967919713191552244770971287877482218471436),(1846,65005063748490917326427443769797182904757862355749746670263451653),(1993,1569443817654399239878714327699427824602628836540744826952),(1918,37388675394150234920511741755417755712),(2194,37388675394151141688762508213939142720),(1971,7068240964111227277332917870319918245497771690660509692436956851127517196),(2196,37388675463476086120198707265583775808),(329,17363180178309163000708501659036222772091244982559533019033430355457665899555517769572820971203846149)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203582573007540097 79027967617211898 153483153931440318 152217495991290430) (.w4 198520984242951686 345450883395167926 109952579373044874 55805689227447390)) (.seq (.w4 238059332302346094 100003325210986158 133493379835563454 201471510826519966) (.w4 312905374652896926 5283413335281202 70375191676018 11479075458580826))) (.seq (.seq (.w4 131800775968499418 39196805841233694 126736519974031626 189931453493355090) (.w4 233558124688252410 348683185636451334 352481233745809466 351215047527697822)) (.seq (.w4 184864289615324762 60560545663358090 96618139250136686 69737102715717218) (.w4 201331129697241026 71004874047430290 202066990728940990 124629211541088045)))) (.seq (.seq (.seq (.w4 202065624941267514 69878183961499585 210761048210081314 203582933931335374) (.w4 122659848928826970 202030440569178682 4579695741935311 34269722609255502)) (.seq (.w4 128144801010094346 78461413936008730 334751338216365858 194854954888005734) (.w4 198514065095988634 137434231291581966 185005027103418146 337421059764987734))) (.seq (.seq (.w4 124633686838285590 92123494527993826 351215047500045818 73402400943613530) (.w4 78326234349897402 117874842926523694 73116464650984162 55945004997347550)) (.seq (.w4 70300044079990322 205415050890905546 34279901557888714 337425316049131962) (.seq (.w4 58201117118895382 348680999430458814 122663477965033170 124633858689673042) (.w4 270007038522886714 202074391230484710 100136851233901345 201471867318765482)))))) (.seq (.seq (.seq (.seq (.w4 58627932488699350 102108189602293558 100137898071526870 193304608944229286) (.w4 238627289970578802 203580614676780442 213959764968674918 55241596692404518)) (.seq (.w4 117874112774080026 233564640335697566 195982946406016823 75656615759382710) (.w4 128849008323794338 100143279857833238 69737094168251302 118860817197637530))) (.seq (.seq (.w4 332217912977591002 353186523140662646 202032686803519030 133500148604672494) (.w4 354169632838454794 71011965008154070 345450883400801786 352907886197182014)) (.seq (.w4 102958133565394362 282991708022442838 52284881134224685 219345107277252034) (.seq (.w4 47077147411808782 19353017423961922 70383776762746 200205191103315978) (.w4 39900308494163102 257485134091715702 127866886781342962 198516281299113370))))) (.seq (.seq (.seq (.w4 133493968146732558 185005035693741146 28221888684691006 213964025578197142) (.w4 55241596692404518 257485701222565402 233563420564985502 126456827447152150)) (.seq (.w4 257518441587609150 100281681764223721 280284890758321502 233559799899431334) (.w4 257806032616360666 348019243733557221 100278662444556065 286479844183574034))) (.seq (.seq (.w4 117026848907404962 189935378857004022 131801725407665302 80574675321950338) (.w4 233557776976514554 348680999498092022 354169632838454994 324473090575378262)) (.seq (.w4 351215047449315298 352344863229322842 153054486159363606 275354685149718303) (.seq (.w4 264381918808083926 118855757485514302 55523299311291098 69737566572447250) (.w4 201471867185596354 236653988975940886 124626917970086766 75824789376272954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100987645696350301 55527852152261582 59322988158715442 55663366788417370) (.w4 337705743225128482 278488108393765358 35536784893215269 198376712095728098)) (.seq (.w4 219520939072885854 13304294787190529 71200144693766 137431383629299722) (.w4 19071533880878763 16960213836432530 8665983606129566 128005429593315422))) (.seq (.seq (.w4 218920532656851834 54679716227260194 205834862599932114 233562604510583090) (.w4 146161939893128694 183738389665746642 80855854043436166 153053807755202710)) (.seq (.w4 150770900338019862 258893045910538594 189080817931977382 295344317347990990) (.w4 126880899729137754 184864289615056594 205551660966810762 36809808022312662)))) (.seq (.seq (.seq (.w4 281551102858560414 205688103407920810 110413243395154038 332920690057218970) (.w4 104923175640305178 105906714558401278 54678208642619678 70304339177702938)) (.seq (.w4 335033478802245578 192464779727019930 58627482737907350 83390825313541866) (.w4 235527118293634566 198516281299117842 137434231291579926 184864289558826574))) (.seq (.seq (.w4 80856498232300682 75789304618487458 354314867017453822 152218350519658322) (.w4 324480920511784538 70164550894266143 79870201878087510 213960361958377686)) (.seq (.w4 55241596692404518 238626877782951450 201753337992777538 75797890106857114) (.seq (.w4 71008228443359482 354176702277814842 125756073671986698 133494153036899334) (.w4 202426450768111358 67207968300017418 75367603229760090 149402544213920230)))))) (.seq (.seq (.seq (.seq (.w4 61856207126471214 65094062800177870 133497911069970738 192744635376274898) (.w4 61892430916425058 45253182049551505 46233710208292970 39205086442096078)) (.seq (.w4 122938879882895662 198516281201855890 45811321758617830 153334771356339774) (.w4 149393516069167943 125472008571520323 79870803321627342 317724932423484970))) (.seq (.seq (.w4 71428074380003814 183457473094291686 154746514353362022 317754743740105258) (.w4 122234260619858177 317971962887605846 313496777686844026 67627346079063442)) (.seq (.w4 97040175457437846 90293890130971326 198519923509891222 152209773488311830) (.seq (.w4 201471871603773702 35676968550864542 353456508437922 154746510157612018) (.w4 100002211439941126 325743464578484306 67626117723262038 96759984675423786))))) (.seq (.seq (.seq (.w4 123080729691628690 135186743631586119 30048649924517190 153478141737508002) (.w4 332916918956265122 79871915577908626 77337313681672922 96899437969081890)) (.seq (.w4 90291149786254022 317719503790477462 346004010764799402 352021998011870) (.w4 291398058447011854 184865913124230582 238063902027224158 201471867311034670))) (.seq (.seq (.w4 61860270259770982 233559739706837850 198516281383783926 124492949349930510) (.w4 153338138898532334 150766923439613530 28650548003015042 70379696621022)) (.seq (.w4 289435653778379982 39199851015378438 29380258654651610 234831097179345069) (.seq (.w4 493545476261346 41307721995714562 48062374354945186 261034190257193894) (.w4 6407135762253 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1971,852707054922124308559766456281552773584305992660703696436245268529164),(243,1569455043722707869475110060426291227715990231090266374224),(2010,474341621717827751173751255445424896075355753803690240328303265813500030422753285),(1831,191583867753439922021785064071141330148175748069589072),(2507,306290522023910747530631962590633507676294),(1978,89690344288331683018978766905382445582321569528946008335351627910),(1559,3488856734801362278967219528769541),(976,8742258338461837719674789098045575),(2504,557134678872669173894886260800),(336,3345389483425189705898361444339932567425024012),(2512,58129158778458332351656271529609590275397004248198091103018083249286633971717),(439,2810200185536841827092248142774676821740355615),(208,31583122011146775389711949419092982123594489659697746983441889647397842739550898995970052),(1854,103678539096350661267807445458704741650313185803938356356177813508),(1491,111228886720091576758796392)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188800725951125713 295197777326050858 42859248906735674 210052529073455939) (.w4 127584492649912530 260998567829381154 125756073591771286 153335673374969914)) (.seq (.w4 29383634359880406 149393520589611553 29347788613821638 153483725287919874) (.w4 231027830717877670 71434177470473362 128284108415772450 67768057800236822))) (.seq (.seq (.w4 109284470133164250 54680386453571106 55663379698091534 146164782980601430) (.w4 139692598098466318 135144070089352958 306178990806866410 12599868557043202)) (.seq (.w4 31315626610465298 51861766655902082 30048649952960718 129130375888045406) (.w4 71428074375030454 153337756459935522 41137655575946842 294361397045298386)))) (.seq (.seq (.seq (.w4 127578535378748566 238340347608373666 53836674189165762 126596117546343770) (.w4 233416055998194378 4152651548262650 198516281383788642 71428074375026190)) (.seq (.w4 280001912591558434 55241781388577474 54680008272848254 55663379698091534) (.w4 54818928990821642 100987169071107606 61860265839494698 351214476184719234))) (.seq (.seq (.w4 331377120492234330 88314842041878610 16261872607659866 493820327821742) (.w4 347272387528560770 347310544139391034 23012127726437033 150238142888223818)) (.seq (.w4 74947271696918158 125751666928324102 139686602266316498 183738393922965766) (.seq (.w4 149395590768789587 125467988552263410 212641879106638 32582337058504706) (.w4 353050450192047234 298858343733723990 264520784472245466 122234260433475886)))))) (.seq (.seq (.seq (.seq (.w4 198516281299111510 71428735782032910 128286900132843750 109284727824910490) (.w4 74983542827977986 48624813011436941 317856925290399010 149394487043756206)) (.seq (.w4 313356641473333758 74952765009632586 100987130336445250 97604942229342958) (.w4 54678217231762986 55663349585873602 201192784492824078 198379392101459326))) (.seq (.seq (.w4 133500148604671498 153338138898532334 345450883389130462 148690223962948419) (.w4 78752844677058210 196015974579377602 238735210730561953 22170692171662962)) (.seq (.w4 149394151724352834 19358261746672034 30328939618435590 188667354396034166) (.w4 194575524152550698 183455080728169974 298857390146393190 198515873244451082)))) (.seq (.seq (.seq (.w4 146161944147596422 135151925403912286 226798864137395722 109152649122355802) (.w4 131802884859431614 331939491725510170 89159181070704598 126878683523125458)) (.seq (.w4 128286900069273658 122234449454108978 64990180369699074 78744844275746833) (.w4 237360695530817942 79590002556607094 57078472590034970 327008113441311238))) (.seq (.seq (.w4 288865230416970210 256779449521078274 64951268170735354 153193952263872814) (.w4 129130375859605770 126880903988448758 153338138636783674 154887251841715774)) (.seq (.w4 58064346908694030 194573453952484942 105492482254380834 55804477955705638) (.seq (.w4 97041463947101738 71431403145333438 153475865605737255 362063644789778) (.w4 127016770836569246 334752669700920562 194854954888005734 126880904021218714))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185003343430094906 263783185190949170 213010747852137702 36952676712388410) (.w4 41869409228496914 342774667711153630 39196724372636502 125756073486648818)) (.seq (.w4 146159753754908166 184862953776287442 334785362915824778 263821843043650237) (.w4 188631286158657110 493798850631662 185000156462514178 205412795203683110))) (.seq (.seq (.w4 261571383261337310 117026230304709974 96617962992371218 332080903559776966) (.w4 128993774449394470 100420821655299370 128283116280809270 198657023167109614)) (.seq (.w4 133493968353299990 153338138898532334 345450883389130462 282249035090920259) (.w4 127580163252754626 211039774648376034 261568643099722582 151510587231766710)))) (.seq (.seq (.seq (.w4 98448954780092926 264378350541933518 329404142701577866 54959683710294042) (.w4 59323168527550002 96900193929595778 55663349585880246 201192784492824078)) (.seq (.w4 198514065095992702 61858805623361594 123083495706787950 29354523134202110) (.w4 348687029565591782 330708455587254146 195419970682954961 111121981788591514))) (.seq (.seq (.w4 54959683630336730 233563914386737862 194579789247456107 294186747507836910) (.w4 30049083924745786 146159753712968994 111116917963558610 352590606127793706)) (.seq (.w4 313355576448060426 261569179949016358 120967373885480238 97745258820864754) (.seq (.w4 54678200052681666 96900726458746410 353887367349865146 317865751462085990) (.w4 149402578573656870 3880372099685534 153055774796615330 198379392101450562)))))) (.seq (.seq (.seq (.seq (.w4 348680999498356234 352479219406147642 139683844973596902 15517204987324158) (.w4 253402385534354562 15974162643622490 70375327075002 39900299895178770)) (.seq (.w4 238626169169971410 152213651824774706 185005035693609018 78285686528345306) (.w4 54960418108414254 14963231310944134 279012987781056998 43708110798655026))) (.seq (.seq (.w4 122938866998251778 233557802672786834 146159753754908166 184863336028376786) (.w4 126604169411138698 23865056736645330 39900746543598266 127867290463570130)) (.seq (.w4 185003888908373494 329404142658036919 79590002525673426 211886948116923938) (.seq (.w4 203722236724847798 189931453393606238 324477406959043394 71428349441545738) (.w4 153337756459935522 294882111515469402 122235192334943450 154890507546463830))))) (.seq (.seq (.seq (.w4 3879985448292654 153056040962425826 125892150867724522 324477407044241118) (.w4 146166522556651022 152218350468402898 61899852828577666 337706503483499749)) (.seq (.w4 55522625021872882 96759984714483226 90566753670073002 313179105775258462) (.w4 131801725440299314 125892150867726590 198660867078163186 133493968353299990))) (.seq (.seq (.w4 122656984184981486 345450883400795870 195560712509757723 118855246532253102) (.w4 97040175457438658 71428112983067326 131771433927772686 80856150366430030)) (.seq (.w4 203722236892745210 61861026185025118 348680999615535598 139692714074378470) (.seq (.w4 188625307801822974 288447454718666414 100987254890501758 333902244571973934) (.w4 66218656917947946 54537475448833926 8803796583970 0))))))))
def a2 : List (Nat × Nat) := [(516,127550160291364786691915910),(2359,765084727416545015455751094277),(2377,22548826935078783822048471204802337110199619046257825498054752),(2298,1557196577343748972200814527505494584698609062989758840970),(2349,862814976987019265059034553992853207959522898439329791000908533334021),(700,12706233312575558234754371318943211719666662920023578277314624),(1387,23112693343561090619116253303361281593221114347584),(439,4564047297787608168946477805666368),(2049,50896200748301878680706692016504444335139062691544570786752687104802436915198569730503197201353107025731220621730191361224656321346856738850)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 233562265297823101 91272128940806202 153194175649091158 92258107364151486) (.w4 221176399707152391 123780392884047386 3880938018934262 54959846977638050)) (.seq (.w4 16963426507760198 127861286200877074 154890395757778058 22589417043206150) (.w4 492583357056114 52989264290316294 153203426961720794 123078685308293374))) (.seq (.seq (.w4 198657023049666134 71428735988600342 79027967459665698 153334968969793726) (.w4 92258107363758290 345444810477471454 66649836170094334 238200945812118734)) (.seq (.w4 40048429169709230 127298666682844570 195840108484041210 202601177329505722) (.w4 218923715352927534 106329695837424438 311102771458411702 54678217231762986)))) (.seq (.seq (.seq (.w4 77478055464340354 54537475448309286 337705743225128482 133493968246087314) (.w4 153334969024841710 287424115370168530 103515629168171086 213015609755108890)) (.seq (.w4 149396724476216918 36952676712388410 41869409228496914 279013679178911282) (.w4 233555496201430542 133493968146732550 48347590041602030 154887251841716490))) (.seq (.seq (.w4 234402870928709134 86908321902561790 233976476112850690 27232877992155502) (.w4 334611931992493594 188662483651724406 194573479911299654 150804292685339118)) (.seq (.w4 198655691597350238 280564205276827902 153475427290783762 151508585766259246) (.seq (.w4 126736519974029858 352479219398936286 324474151457981058 345450883389138614) (.w4 149394925087531431 65099654972639954 192745868083792730 215545220057761774)))))) (.seq (.seq (.seq (.seq (.w4 70383794324602 9085318479020810 149397429062795910 146159745064176126) (.w4 294183470505464018 237081123264202222 205272067251705274 311106899097884310)) (.seq (.w4 105063917450763530 127017260517100414 233555603822682694 39199464419560982) (.w4 198655691555148042 127307199996727550 153198852974511122 234405427434295470))) (.seq (.seq (.w4 37085941144951858 126881973262025478 48344523522773222 27272151132344586) (.w4 19070739273548541 40186310529843682 28358880954351626 227230104689517386)) (.seq (.w4 131800776238638374 185008244006002470 48344016683209010 198516281198711046) (.w4 71428735782032910 150802630514911010 39198175934351918 324472167127257354)))) (.seq (.seq (.seq (.w4 351214665270497510 118995218241529434 71432678631220458 53973503537749651) (.w4 149399322895650466 307864868588029518 44123283511379826 291404191717983218)) (.seq (.w4 192603133377847082 152211465754056038 153475427315814458 192781237165298822) (.w4 202601765823909101 97745757038781726 192750137214044034 154887247546884214))) (.seq (.seq (.w4 90567698459598482 198376617356103246 348680999498356234 352479219406147642) (.w4 91695075838988162 92258107363758290 345444810477471454 226800860171183870)) (.seq (.w4 218215161543855138 291407559000002030 352923943772430 52850828894208006) (.seq (.w4 342775514030474714 129130401657455834 133493379735165422 198375135843648602) (.w4 153478691559904390 308711312158922087 60626450586076858 135182212304666829))))))) (.seq (.seq (.seq (.seq (.seq (.w4 63827404015078050 23725048289005798 95778206808740014 182049466753684522) (.w4 111540028114537170 179377163973366774 76782571384673350 63826128225897726)) (.seq (.w4 177405039519273950 175856867015857058 173886486342865790 172338322429645634) (.w4 170086466779681558 168679044675343062 166849397170049706 164738270418375290))) (.seq (.seq (.w4 163049369016930878 160656762993316366 159108594784997834 157560439462236578) (.w4 60591510977450354 210333419882615742 263681346125893890 7530183657727594)) (.seq (.w4 71620763125214 149397789544480778 35678037810152678 195419970620691902) (.w4 211044756739007306 127159441244492606 171495757227300194 290838948319923734)))) (.seq (.seq (.seq (.w4 39197570318798546 183597463232648802 184864336961541222 155871546650726458) (.w4 156295124940034378 153481165453071442 198520984156180670 154745547993060870)) (.seq (.w4 203582933929236126 92256209044308610 139683844948822214 345450806276722918) (.w4 226800860295701510 346990710740815342 218214740840089122 127861285923782666))) (.seq (.seq (.w4 306745870692189662 128283854911645198 292383328324750838 198515868949484682) (.w4 153199102028849679 52847758171505438 40184575162646638 334469863239655930)) (.seq (.w4 126880783663700230 292388276045416430 150807153169601674 198375548216478254) (.seq (.w4 156298341842359654 201471931689931014 153474920583337574 79026915147583698) (.w4 139683844948824294 324480920320806610 334508543861135854 293790174880665749)))))) (.seq (.seq (.seq (.seq (.w4 313496665951768706 335031559069309522 74383785122398318 99996349952494674) (.w4 312931491183922714 153062225779431302 227226557052953102 198516281299112198)) (.seq (.w4 133493968353299990 126738371347285998 151506704526149830 61856941626165794) (.w4 351220944329712646 201753402404443738 183456910455805534 22593089369871494))) (.seq (.seq (.w4 153199174962813243 7530561632278418 351845979063774 35537291740127830) (.w4 291404191809344954 192603133538932590 126736288078043630 39198188818598086)) (.seq (.w4 201612248314875778 292387735013758622 91272884915475594 198510916811560070) (.w4 92258107414881974 352479803699562206 351215047409470878 86909523489302106)))) (.seq (.seq (.seq (.w4 212311973877055678 211459195278923314 12315661990954462 188658880203128842) (.w4 185008351274146374 146161939880547846 116468267007645231 119137447245324938)) (.seq (.w4 199780766901405218 122658865361914530 227224607076584286 154746510058528886) (.w4 153474920583337630 79026915203027154 61857993835612706 198379392101453698))) (.seq (.seq (.w4 146166522556651018 352479219397758674 139727683889074406 89159172657978753) (.w4 16818702410418158 149394151727366214 153337356970302114 50455349719236679)) (.seq (.w4 339107835080540166 85922850267009198 41457778546413830 41869941834712178) (.seq (.w4 52714583902852318 61858728217224530 151505381538077274 351355161948528002) (.w4 279998918920701894 2508830298543702 0 0))))))))
def a3 : List (Nat × Nat) := [(1956,190088477435363819013355709938074209576248258581282912),(430,33899370839954738983792008298442637448),(992,557134678872678181094141001792),(1888,4594480305390018042866899878299656365247013010),(17,5206383206532706080067055710961456877132659217302298876517916134784675334170912867001792248680796503523554785461176962695172)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154745595060494433 146159753755039242 153336304685747922 43702741930937942) (.w4 122235192413065470 67773210617417958 265828237092521506 127867230484632817)) (.seq (.w4 151512017314850010 146161939825498606 153056698069356242 185003158765112746) (.w4 92114866153128006 212418185172553958 500417395229414 230880556216418306))) (.seq (.seq (.w4 332071411635004494 90285845550665902 153337292597825038 230920641269797130) (.w4 14848301326205369 23855740863184910 150238507943536442 150802840930029698)) (.seq (.w4 126317503049437242 125192917305168063 55239938847607842 337281928791000194) (.w4 16963452363540886 50322746984828398 41870397070836166 279013679129759282)))) (.seq (.seq (.seq (.w4 150801123176422022 353047035654245894 126878683633362138 129129456738174958) (.w4 153053352288260354 298861663773068714 2468551965480070 198520129700564866)) (.seq (.w4 122235192441251510 345450883395162342 109430318608983259 70161539974629598) (.w4 151514650334140998 92116489440267766 96451108972466406 29626910034037434))) (.seq (.seq (.w4 127867290547718354 230890640870679530 201471867311040278 331935162534008422) (.w4 2468547658064174 153056702390928602 129130401628753318 198516281198713326)) (.seq (.w4 133493968353299990 139684768577030126 345444844676785158 223989932906227454) (.seq (.w4 351361454289259246 59322988158715418 55241137143483310 154891911896440598) (.w4 351922140664761846 353859537011673658 126597930197918942 329399023056523474)))))) (.seq (.seq (.seq (.seq (.w4 126880908283553554 71428349252937398 324474542244046626 353930141165883622) (.w4 278029856853788605 149366205544342674 126596126326858974 265195417633624294)) (.seq (.w4 54682946004519790 96056288682509850 330671273869387598 201471867311034670) (.w4 353890210717439590 348683185669210182 124633802750758610 152217495833479738))) (.seq (.seq (.w4 2508808830914822 283238922097727577 28365787455068251 294499888337588434) (.w4 50454975867716042 352296872772718 45529971199901702 153193995389043978)) (.seq (.w4 129130375859605770 153334801504997434 104922853699260675 211566690825603874) (.seq (.w4 284649380786541870 69737850080665342 64530202236093970 332220399763654274) (.w4 125756073672380674 92116489388625618 192990957175640318 100705779920086058))))) (.seq (.seq (.seq (.w4 69877840216131170 233556582847684318 41139016869545966 188662505133901010) (.w4 353061382594830 48625384212856834 151504771946453538 154746510058528478)) (.seq (.w4 189931453393344098 149394151739298050 80295274882207394 125892142277921014) (.w4 198379392026738758 348680999498356234 351214476103323878 153372941018539610))) (.seq (.seq (.w4 351952085388433781 279154872064877849 313212948980762410 131801725237535970) (.w4 351916557166383358 133493379835569966 90567384928815086 118995609391173022)) (.seq (.w4 124348101770938306 38352097497646098 193585641445982218 225398309764274014) (.seq (.w4 198517355004628530 128848973849365970 199922324697585306 226806530653460019) (.w4 55241893085120622 199924068485236250 153475564911141022 151504952157735802))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131809142585237354 80856150298661118 183456957683011066 203722236892746842) (.w4 203582933929236066 102390266171168022 71428538181161222 152212054104155938)) (.seq (.w4 198375548006377214 324474117278213814 6834647258601966 7113898224461334) (.w4 351850174809566 318283566126145778 2754098386511490 198378614502260854))) (.seq (.seq (.w4 43700186467735050 197528760956003971 143345433382422934 50746475573215858) (.w4 35537291699355650 184864336967573594 141793902173693570 124910330076143182)) (.seq (.w4 147147102311617870 248617276582205058 284053150152724582 274930685921006794) (.w4 352759431583178958 43700186467468074 144610554867787563 304912276208428842)))) (.seq (.seq (.seq (.w4 71990955587345306 190495318107426218 138843719299960286 219173168021049134) (.w4 5568848153739566 22176735072550914 272961426096587574 147567068501318554)) (.seq (.w4 7957855129501806 346746159617998914 89023773679359469 87151899261210098) (.w4 105349696123246050 191619903716395830 345481579580298570 79870339320190837))) (.seq (.seq (.w4 348716149502711074 126917157944365069 127301565881322401 10485318954067458) (.w4 295206113857568778 349812151967360758 251853616032973030 348678821858970546)) (.seq (.w4 204145952530830626 136732532468422150 3874088714702946 202736842431073926) (.seq (.w4 219207869399011178 234548149004337654 352670511989490 48343698776195078) (.w4 147704241016088066 126736893636186126 71850479981111038 198516281197923802)))))) (.seq (.seq (.seq (.seq (.w4 138843719299962382 134590942541844270 241720521057966070 294356139924324354) (.w4 128989788696940106 147426167733264559 234824384168921930 204140682536492938)) (.seq (.w4 234578089356629678 1486683819286725 190356577877032962 202736842549169630) (.w4 86065369096359454 23573922310196978 183597660965119806 102810743414919398))) (.seq (.seq (.w4 144615356556050662 222297188664940934 229617586895916470 341644116423280962) (.w4 78745556139314618 191479308056860534 202879031729919258 147147102311617870)) (.seq (.w4 147567429230595574 66078005395399086 79870390909209422 105343704500471450) (.seq (.w4 121671069924002506 99016328611563058 304915364269327898 351220115476780326) (.w4 83432048458534946 12290112318154537 350939375003698514 198516281085460546))))) (.seq (.seq (.seq (.w4 291231758366081254 271697713768900314 147289493411661994 92257836833384234) (.w4 55522805397129762 304911649256573874 233558365495305982 204425013797000482)) (.seq (.w4 198657018705286822 136730707111252054 71856552283972614 54682963209430510) (.w4 55526967217161882 233558275122727402 125755132922893602 298972328938769822))) (.seq (.seq (.w4 250875248272156406 100982362912525854 130815613862610474 124910329974818810) (.w4 202736842549171718 222262224454356842 97186243037956618 55522642164254410)) (.seq (.w4 105063749938513434 232716221110200027 54684255961155166 349951360642393638) (.seq (.w4 190071791439387118 232748364610344582 100982362909776885 3871975619076271) (.w4 83394063700795566 138843719299966718 324474714253364638 83432856002012927))))))))
def a4 : List (Nat × Nat) := [(2399,862810863326084117223211297769331842349636806249972657829585805688836),(1558,49187399216644127644543187613131227142),(2500,23112503754556306802904820845717427388877274079366),(2305,68009604354550782814126144),(2464,57450578834966570574672799492976680315563949016608604705039733913029462695940),(2463,103678840397234708117378255176668631520267288707558328383253504011),(48,33899391134747974785265786652003106960),(2454,91721924605248718565929010423403929658),(2477,11155835370735074783672633799081998),(901,91721924563152410369673104272055173178),(1666,956093484667699389268701553589755687796954237114855946378287408833060691367133188),(2506,1557204052558055293966736290416290235026515749535373058077),(2493,968653927492886526843217183349290299456595414738712797195),(2261,23021159899500367487828758095777168419882644602944),(2486,359950318076275389344848812890412588203312232268906560),(1653,1551053870981287408265848788693351838226397136199573307456),(2091,20366358489391810478176),(2495,20554641724594668150271587994640839992528341631040),(592,7935212974021726427899635165997386133148429637539535234580484)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198657018895731009 224266186552543555 49055795871029514 10626807877406238) (.w4 3880728449056774 233557669481090694 198654776774432034 8096913337421910)) (.seq (.w4 134587068471250794 221450831053921922 8092777144198658 147705327745565786) (.w4 32757653506660503 291397968391774293 211155657629938 123505399043004566))) (.seq (.seq (.w4 260582467044182186 204425013796867518 198375724171990694 138843719299962382) (.w4 91272674411482642 55522805437899182 62706456009580718 343618173567568594)) (.seq (.w4 190491933770451518 221488420647409286 221454430111336769 147710838379318814) (.w4 351213187562934286 190493999649727318 145317643764305374 318322916462104426)))) (.seq (.seq (.seq (.w4 11470459642250089 318429225588163666 1478686404714630 5418635967398230) (.w4 318005428061937970 141794086820970866 79026550221901446 318281671839123702)) (.seq (.w4 145315268687630126 125755132882916878 78717154807189354 195134965100517678) (.w4 30930900797822274 88456593298234357 217094626005657287 119840666654644647))) (.seq (.seq (.w4 122233586186257954 78189615694420982 80715400168807918 79870339367246246) (.w4 104926422881207850 54679462783944286 233558275087603182 190071821508613410)) (.seq (.w4 71428113082422598 13731248045658146 30057093818155354 128711589618877530) (.seq (.w4 318421670737805314 96057104698116606 115059904042965838 99293405547793098) (.w4 54959692214241502 248615979471013418 102816794999988398 16819068446379410)))))) (.seq (.seq (.seq (.seq (.w4 317864742112395514 190354580617235290 124910463181067586 198657023049667918) (.w4 138841370004623446 28362381393858002 246787513313988706 234584111059767330)) (.seq (.w4 60735276476340605 100980816541452986 190355139041763318 191901756744865062) (.w4 97291840154703490 122655944564083410 97357337473255950 97327100914375077))) (.seq (.seq (.w4 234584110898684758 187955918573869645 294222407482286386 30048787383789070) (.w4 127160828528755802 251857936772173226 55524020893327534 234543016519870134)) (.seq (.w4 198654776687661154 71428512514379862 324479992775118882 27796089910761995) (.seq (.w4 96202072785096682 64391509233439950 97461112437934794 105623637681571378) (.w4 19070657698270134 222860576736346266 318146693964038146 297317068816843230))))) (.seq (.seq (.seq (.w4 141794086820979534 80298135419424390 125892142277921014 124910330161994250) (.w4 138843719299962382 324474714253363182 8796606299415595 198379190298935414)) (.seq (.w4 30787191198651914 43703364852982289 94085890972654442 123641824267275686) (.w4 127298744237498782 211748336680109586 30755021717052406 190354580636239198))) (.seq (.seq (.w4 202876901424698662 144611637038486862 202736842501719130 324474606698041194) (.w4 1619479972324123 13590511338979334 13616620730384386 143347061169530137)) (.seq (.w4 107453920903367974 291263454178121822 229616135091978626 118854675169876890) (.seq (.w4 55810666975529974 123640265130706474 105345229394480670 122663207507004330) (.w4 128851971754363742 123786152365728538 190494145638373870 204005227927377310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 124488370986882730 79027967625988078 91272674362724350 325739732287030362) (.w4 138843719299960866 499811007439878 350226857002468262 122941783170688722)) (.seq (.w4 39199202410696106 349701977467719782 13163454395387633 12175401218676626) (.w4 32730521233624938 123507834058113070 251290618800834698 240598641350089006))) (.seq (.seq (.w4 97462379340826358 105626686981082150 349671272974714410 190494145638367482) (.w4 124910368691524890 71428113082554034 130815613574385662 48347564424106070)) (.seq (.w4 349701354831417442 115063078144121401 55805848063511242 105063754186163738) (.w4 129131144738052870 316590562948485210 35538971031569886 317864510221392954)))) (.seq (.seq (.seq (.w4 291261873763195462 233557742523852498 202876901429286302 204286694376543910) (.w4 71430337871549958 147142240358043682 147564731991135874 226800860475789414)) (.seq (.w4 109291900648230314 100840096255510166 191479308056861686 125755132924335386) (.w4 202453529374138783 194291884503664950 232013976814815086 97186578045147438))) (.seq (.seq (.w4 57494680750328870 55804082785159042 104929055422088746 122655927392865206) (.w4 349666222068926990 39205039432993626 79026915197259878 325740784501852706)) (.seq (.w4 138847245447006190 190494145638373870 202736842542880158 318316852143132706) (.seq (.w4 191616790085966709 123082601460503882 248895925438948123 316173689043884854) (.w4 55523376652028094 191619933880525866 125755132924597894 264632334466222650)))))) (.seq (.seq (.seq (.seq (.w4 254281294816683574 92120290374526673 45504065096981562 276767707802961310) (.w4 42860623296267762 248895925438945739 232291732212489014 297308827030724914)) (.seq (.w4 140956181779645410 125892142277921002 127164075407648466 202876901385116730) (.w4 147147106606585166 71004874048476802 144611942077894278 269445076356212451))) (.seq (.seq (.w4 197526733599218418 233558275330738666 92116523871966886 17671562734962658) (.w4 2322424108491502 28505404016762762 49891450406606047 236658979438265330)) (.seq (.w4 276201094201152646 55523080427736610 190355040089081330 124629099883859422) (.seq (.w4 127157190526044730 17671678411900254 291406051520218258 71444671963334) (.w4 46233894911411606 89871067668353118 97182747095800802 55810082916207726))))) (.seq (.seq (.seq (.w4 55527955090048538 54679720517373498 265931428038517166 41873317763030374) (.w4 195139655240451422 202876901429286182 204286694376543910 202736842549171718)) (.seq (.w4 249179715371338298 350229412470391594 125610545932111390 243267525409056098) (.w4 108017699549419738 105063754207528554 265087222134408746 190354580537806226))) (.seq (.seq (.w4 249181570909279526 350229098866477626 41914489340240726 298996907835335505) (.w4 80298324298507082 190351333542529274 198657023049666014 249179715494023254)) (.seq (.w4 145321170121592622 291222326907965538 297315033127657202 140952921997381630) (.seq (.w4 95634033389805058 68754104984865002 112803706142002618 147423852862309230) (.w4 68787141850241946 0 0 0))))))))
def a5 : List (Nat × Nat) := [(592,7935212974021726427907803770552839996792076429630325888622609),(232,5395462658363867623710238917623819),(219,1361810818858828832710870818979),(2481,166839179553723753193300026),(1641,181106453669678006733718453726435847497574312875655232),(691,626465669372216158814773420096),(218,119737816193345640721200559426989603634432844887195664),(96,539255708975545708809512635255280308115936901104840035109424404201483),(2151,23203847623222543244980216934165844760049935450206),(2261,37388675490714695993201659776885915712),(2314,11196447240429505565947910348341407),(2246,11155949276634301136773754226311331),(1806,23021159918556679002989687183606290068416901152826),(2484,23021159899500367832659437359665800005237470920762),(1650,98740619157384255996647129461225532281509088214848702661697568779),(2488,2509111538646870921686753842252211215001026618),(1335,103673717797890919637004283236959208387414514820143376711473545220),(297,2810200185536841854326626554237210327981293632),(488,769509435811861099435207210416025652460789804058553308270445461048945001964922776108799337668750933863530578865324096110982330458118)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122938703698003873 101121554098359722 247075164244216630 41877088826893750) (.w4 190354580636238634 194997590647051586 198656821190397406 92116523870654550)) (.seq (.w4 136734074298632162 324474714253371106 19077130449224871 299000588911050754) (.w4 128004338603723594 68786308693038606 322081425140947901 231584479954144462))) (.seq (.seq (.w4 235527959975364514 194716124279675254 125755132924595678 55523376832645690) (.w4 102110861154262450 54961405944073070 97186307486321578 71010285688391218)) (.seq (.w4 283909698297861798 8382326903342550 123646544600170974 147710915409414318) (.w4 191619933880522018 297311781888658910 147142111401154062 19077130449231747)))) (.seq (.seq (.seq (.w4 298996908124078082 295309636554266126 124348771646772362 248621434088655690) (.w4 28224865181698298 97186307505070338 105484424759020366 102108189821307818)) (.seq (.w4 204002801331801630 147147106606585514 249179715371338298 245942100312395342) (.w4 122660883738725126 229373108765005094 276769232348979077 235560704907092274))) (.seq (.seq (.w4 235529781129846941 43707651109617910 28225453507543670 123642211016843522) (.w4 147711293541649294 103373371061636006 247067738202770982 109430396080035714)) (.seq (.w4 267480854473017566 136737158002314654 190071791439387118 191901791116529118) (.seq (.w4 202736842549171882 130817662323068406 324474714253368234 39337453024224995) (.w4 33989308451070086 317863050169876482 141794086838018306 122238598453205914)))))) (.seq (.seq (.seq (.seq (.w4 97182339136687698 55809919683071230 105486520743560730 228920096923650986) (.w4 102248927119088502 124910476105027102 147147106606716422 71004874047428226)) (.seq (.w4 144611568415739526 147567691329248862 184864336962822279 28365693018379354) (.w4 80295038648525058 34974599560890610 198654776828560238 264767995374669910))) (.seq (.seq (.w4 123643476887965098 250131296565271182 264803178649291642 100980816541189674) (.w4 292952768052792114 190071791439384674 92118873207674502 144615373646530530)) (.seq (.w4 292984701172391518 211747778300812785 54959657860531810 97323179488512234) (.seq (.w4 71012751174211774 190357166301186618 191901756744865062 314030235337297954) (.w4 76354413831095794 2332749501106834 243274371516670258 191619929581099930))))) (.seq (.seq (.seq (.w4 202736842549169630 346745979223740206 314312685045088449 346717490721530114) (.w4 77618488012642522 71850359840245290 198654776774297598 144611942034640982)) (.seq (.w4 141802234693324311 122938703878885470 304493151826677138 204425013796607266) (.w4 142643631485556390 292984147013996394 5005236822278301 298997036678718206))) (.seq (.seq (.w4 13027840579666538 124910330131451526 142641681437496846 127160493478580310) (.w4 141802092929130631 248903540439983842 126883785863925162 124910321445965342)) (.seq (.w4 147147106611828402 147567493658646146 110100841448804142 346710459816676926) (.seq (.w4 223844978912594366 250161136889431898 77196262662278218 71850359986390562) (.w4 237497588994607102 292952768052797914 190493999649722382 202878941535606042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204286651426870950 292984439073738710 11470159173976101 220338276073482) (.w4 17240413484819198 198516281407381810 8093313970148878 280982921913345751)) (.seq (.w4 29772041307236166 71857163068417863 136737265514778074 147677385749106538) (.w4 123078663977379626 316065387172138462 304489548240987861 280991700842388386))) (.seq (.seq (.w4 233558034759231302 124910321446098210 202736842554152626 292984769786220502) (.w4 305612385839554617 129130397357510182 127163916628990802 4439460923248094)) (.seq (.w4 147569443577991126 305654171692894190 221311386295673181 305619142075681586) (.w4 125892180933286810 191619903749298574 60730406050534730 233559889963191206)))) (.seq (.seq (.seq (.w4 349241771773730830 190071787101817318 314063291535562370 102253986723991654) (.w4 204145952530828830 71428628478496854 81983420296369947 125895531110013698)) (.seq (.w4 81285346553930135 96060072570331542 66506235105059350 88316349783153458) (.w4 251858520861378082 110699361234786074 96618791967067122 89163226910623890))) (.seq (.seq (.w4 190494145678610446 202738577709536582 71428778742847150 125896328798507042) (.w4 306183217228749198 13722538679273114 294352463389327706 147704262578217746)) (.seq (.w4 190357153212866866 198516281197925658 202736842368292366 138838440714636754) (.seq (.w4 28362956868226494 13761524270305214 633703110353633 9079051934827278) (.w4 16396782842086482 4437008536768446 71428074427715670 138838440765886498)))))) (.seq (.seq (.seq (.seq (.w4 123498143550771158 213436253806834 220891815172573702 315331467326333778) (.w4 248620197071618666 124910368691524898 147567746933003790 96018429651387214)) (.seq (.w4 315859697905371654 298997427526762502 16396783125332542 128151071794070106) (.w4 9081482976238606 55804774317755082 208083582824678938 198516281197923870))) (.seq (.seq (.w4 202736842368292366 29770413407408226 311493352594018262 307309430775153574) (.w4 34973929722418358 124912107983537378 130819985818719758 258324954826309891)) (.seq (.w4 20196463086862882 297308809834729018 141802466318287314 9081324231271138) (.seq (.w4 77197460958153802 211742628625581602 13725897473072118 292947261783999310) (.w4 190071791443842338 191901791116529118 198514662069180074 142641681437496846))))) (.seq (.seq (.seq (.w4 147569443577996118 184867582883636230 317292674210792430 147432988305458650) (.w4 129130401629412250 304494861335203358 195138336765446138 204425013796607270)) (.seq (.w4 198657018760074918 39199743497801826 138843719299960934 109289546790512151) (.w4 147285284161129554 128427457152355494 294499574755165634 775136407520746))) (.seq (.seq (.w4 316730089070198790 94226632649801918 194997745155508214 204286694387813854) (.w4 126734243740325382 142638803890147326 147143838089282650 109430283114485378)) (.seq (.w4 294360052596546574 127165905085730218 343051620050084314 91552517304029182) (.seq (.w4 194997603536280046 142643631485554142 136730337692684138 130815893036508695) (.w4 316035335380345294 261726002 0 0))))))))
def a6 : List (Nat × Nat) := [(1676,103274273890059335062843254257086563709893312103153668),(1881,735051788119712154184260349897725657219168),(2261,4564047301112633590064343933321280),(2231,23203635706241163887656815949235193980702354038801),(2488,40047131482289969086117965555978961040),(2485,65005264683184486319744101643780624680451989117343855670265618449),(2513,1739628285612193909097999657717764111810682909),(1478,359199197199426970051303873592580322577523589368766481),(2149,44945992891493435068159195858940182653959849246860),(97,168383625007857741255201612197481514712767595507351611),(2232,9087153400580964395402024285610048),(64,24709296251438649964980016252934632669531294045558719232991263),(2081,343042014531796690400546629505858648211520),(2437,1544923888817823852832581777188253475992043051876214210632),(1996,1156058822396740156943902887640144603495475476244857382851777516684556413353564523198199973477454084321828893)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 343052041274466097 190493999649722158 204005227927377178 138841885400698966) (.w4 16686713842405474 4434865138114618 111262632399701082 281021335898628270)) (.seq (.w4 221028734688370937 305479693079745718 280989982611014238 198373301850148798) (.w4 71428778617673226 147705190310151410 307274097048490070 53559472967713266))) (.seq (.seq (.w4 34973929722421982 39196749868242446 207805617026278111 55524235645491470) (.w4 147285537795285166 147712968484922078 194997603536280046 142643631485554142)) (.seq (.w4 140922385690202210 204427041022478386 209637376558864046 1627537069507490) (.w4 20759408745316354 314056360260993594 76919409085189638 190351286334589446)))) (.seq (.seq (.seq (.w4 145315268688811326 147145397028984334 50595759512589954 16396782848123666) (.w4 124342058572776026 119981816322263882 252695837578694202 208083514104810422)) (.seq (.w4 142637579855924058 126738611725996118 91554149367875566 128286655275274238) (.w4 207805617026275099 127162669969411646 9084283292294086 99293594543921998))) (.seq (.seq (.w4 55521357987776586 91558994251288590 343049807835893138 233558365471706642) (.w4 145317643804677546 324474516684869590 288726726251028615 55522805374853590)) (.seq (.w4 190351230491238574 202738577721333018 5419997746865687 2331787141784094) (.seq (.w4 21753565103587554 4439293270492130 126741724608299378 147708390062627642) (.w4 127157250617574222 312798660972323522 267898136283652354 130815893004292186)))))) (.seq (.seq (.seq (.seq (.w4 191338424489682454 4439293345862982 202736842497003370 233140704616746398) (.w4 13581174254665774 290553161315844686 198657022892638674 242948225679556734)) (.seq (.w4 4440817139813594 141796861442461110 123786152448034486 204005227927377186) (.w4 142641879190671446 221170613310426578 46093187560441090 21043774235544870))) (.seq (.seq (.w4 299006468630450278 43981532430672642 198655399483612058 29769859410104406) (.w4 202425316696854486 190490722604878246 349348163542390174 783112168474090)) (.seq (.w4 126171791837822982 93380683132240986 144608677787013222 202417134795165546) (.seq (.w4 259034732770172166 47221363922897462 82967685084810286 194291884503665958) (.w4 269590890311781838 130825118550003646 288731824455615038 112804809975990006))))) (.seq (.seq (.seq (.w4 111960299177052770 61715452437138222 127158186946135706 55522616392878802) (.w4 105063754233618422 222860576717480110 122662266782418926 233558099183734350)) (.seq (.w4 191338415949813026 191901756758234438 324474714145755222 50603975899456342) (.w4 299000567155073806 301952931993814710 249461697220122798 129130375859605606))) (.seq (.seq (.w4 124910364400096546 147147106611828402 123782793702086274 18762907210024650) (.w4 299004114798051406 141802234390185154 249461061552768498 245100364038606950)) (.seq (.w4 104921474804550090 55530575147109290 191621217955030058 191901756684178762) (.seq (.w4 142643631485556238 91413502087333858 111262619511525390 301959967426677558) (.w4 91413502026126630 264523047091015694 88314794834201238 54684127107030630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 211749917454699314 195138336765451254 191760675659126054 91411165676508806) (.w4 272821298589768627 147289897166244778 144615382233063814 204145583237305990)) (.seq (.w4 126173745235855330 124062997493122790 69320160335439322 112521578542996226) (.w4 105203409349970294 61715143231736822 55241132825970838 74522765748930074))) (.seq (.seq (.w4 233558163627903042 190071791440434466 202879040319984966 122937926323604950) (.w4 77138765778418 198660089736135146 64142023043515618 184865913218472637)) (.seq (.w4 127305487205861150 124626857787464566 236686183767147746 183597660968518285) (.w4 187260120242029354 25554641202906910 226378992489661730 77618488012643074)))) (.seq (.seq (.seq (.w4 85217208697030186 198373301797587202 28501508391768150 129129787566133038) (.w4 147705469464678494 288268162337672594 299004114785213330 141802719716901470)) (.seq (.w4 147705469378038134 198373301740572050 147564126456452618 147148631176187694) (.w4 187260119992211074 46243051991140126 333619691517448286 124910471810060390))) (.seq (.seq (.w4 198375724171990662 147564126460252246 62108808162643758 194290218061465946) (.w4 128989582534449878 251146707365207686 268044130881571322 202878889994946818)) (.seq (.w4 268073534273688910 318426167348625949 140952367724429390 42857054194049330) (.seq (.w4 336721225086992850 70441026579402686 97182678232796546 97470286400392302) (.w4 74664576960759346 105485970952226410 267479192320674730 195138336765446518)))))) (.seq (.seq (.seq (.seq (.w4 204005227927377190 147147106606716422 123780787952359042 318287044794453514) (.w4 145319043913945186 85255970652365830 35402644646469721 285598715518714750)) (.seq (.w4 55523217928815206 122938523507034370 199358571550285790 51863356057392698) (.w4 20760168998045146 48344961703804934 91834030932037734 198375303292587538))) (.seq (.seq (.w4 147148631176188002 222964799505110658 48344240195175894 184864405580746278) (.w4 290700822133280870 46938553285551670 202876901425093102 71008121111385422)) (.seq (.w4 147567493807014698 145319043827568430 318282183053742166 29915732565009414) (.seq (.w4 129131153252876290 339680431718209510 186547804990670182 248614115436334622) (.w4 202736842480489766 301953151063363542 147567691390717802 272652915544624942))))) (.seq (.seq (.seq (.w4 55810533859068022 282672939824514762 267480854653111350 123077431351911866) (.w4 190495318268382782 71011776134059686 301997367820881770 71762776889277)) (.seq (.w4 188659829390639114 298996865138499258 122938703783862486 198514039228927378) (.w4 34974608037320206 248613436940947542 65515410989878918 244075384086923814))) (.seq (.seq (.w4 318141419800037518 2323562409427182 299004733484500946 57774553694145234) (.w4 55524162822015134 267479192387390318 233561449243157946 191338415949813026)) (.seq (.w4 71008125337933126 130815617970278190 276801642260271062 190495567173715685) (.seq (.w4 235913786582832410 77058102330991434 120684966892210854 69036151232992658) (.w4 128988727766222766 112804809981626102 296061642 0))))))))
def a7 : List (Nat × Nat) := [(2170,23203278830344569886442185545683866319078910345247),(1996,41875570485073103371116773715756589152),(2231,128153664056053059079995432),(1563,10061293373790436044316121956450505),(2437,348486532402531706723245504456569497198688),(2239,18818439422144479608144502387002400614961826209809),(31,586444667123438482174632928385880640584868481573672001396541304733708),(2064,1190974790431205680924786450589),(589,10142205131433213429632692800217237),(986,4564047301112006400765837808566336),(1772,23021159918556679003004546090855168970353581752378),(455,1544851297766183283990728849959062248804887922379009048580),(2511,245029226664581936556283317546509005987845),(1668,705106937538509672299787577121241681166396),(333,849337061588718216375600208061128388123428136475247598553515990417467),(2145,343042014531796680124197547435594214867008),(324,1025081455991826681363613081742),(1966,188590712288653920308956206339750208254849038498398284),(598,1243014514526868129708017737879),(2258,2559855797464216189481825911240466139084461451291059733682774014593727619963951399888443036101476259675119622)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97468650229143821 105625299736266290 127159462549326774 339818828451093518) (.w4 130823941598940586 190354580636246406 194997590647051690 198516281270537694)) (.seq (.w4 318284016953005582 145315693778243030 229446506619539246 214281490301552898) (.w4 20618048486572578 221028481015153230 21330940069486898 301848070512378322))) (.seq (.seq (.w4 775694758910489 20065273330208862 144047922459118854 91833300673564214) (.w4 276769855281106362 141795495650860586 233558369521705346 124910471774278946)) (.seq (.w4 122656893852653234 204145583113444210 147142386442770054 102108928437589634) (.w4 92397838963542894 144617353624751310 112804608165879226 55805105024731850)))) (.seq (.seq (.seq (.w4 269445127747601946 71008292915317614 245941039434893470 109432973057395462) (.w4 190491933802038826 314097076719131118 191760675693203469 117305609505770759)) (.seq (.w4 222296707609855902 147706689389662142 54679668930972346 251856197420256050) (.w4 195138336779477726 147147282631824666 247209570989708930 202879319492986850))) (.seq (.seq (.w4 267473291037709990 123785748684148126 267900593232978655 191619929581101790) (.w4 204145583113444210 55522702430246534 233559675278138802 86908807221912287)) (.seq (.w4 134616260300181482 128000773838674062 226383218929115006 5419563722545086) (.seq (.w4 314622982397954570 144608295426398770 2324859462032826 105491872231523890) (.w4 102113270809562026 204002801331801630 71008125411858090 57775107764326190)))))) (.seq (.seq (.seq (.seq (.w4 190491933802038826 34974608037321198 130816159187538006 113789667620594411) (.w4 919292777925030 45394366410071778 2331130007191706 114494454620692786)) (.seq (.w4 54680403415205590 21753539252525934 190071787008099298 204145583236255198) (.w4 136728636933215918 233559675278139230 202736842485989490 184864336964264683))) (.seq (.seq (.w4 184894736652507698 92399768448471141 124341826576916566 105626459341132934) (.w4 252556564873154574 204002801331801630 128847337516373674 191340791021379842)) (.seq (.w4 202736842549171526 190354391654899559 185040464886568230 213429034645652001) (.w4 118293447580130806 66220164593028662 104924305347250638 100840079097660962)))) (.seq (.seq (.seq (.w4 282819668891212654 267898136283652354 130823434966208602 55522753881776862) (.w4 301956024579465646 195138336765447982 191619929580836134 191901791116531110)) (.seq (.w4 202736842549171882 138839699369955286 241967100791558178 232998121327764398) (.w4 95915533979945470 128989638368889178 62701654240732510 115056609789675474))) (.seq (.seq (.w4 111960243342478470 313776113694346062 54959692248062798 105485970987748390) (.w4 228920096923650986 102951450608081782 195139655221316442 191901756749190438)) (.seq (.w4 124632759197439618 28360770976288210 144615300642312290 138841967051218526) (.seq (.w4 347658214357274414 48344240137242070 16399858139730022 64077513800876838) (.w4 147705469400064318 104083007061691258 211741219923105954 43981115838498102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147571831469185946 124910321446098210 204145583237305990 318282183053742166) (.w4 252280295280543714 145318988084088682 69138724902080302 70442916206020258)) (.seq (.w4 67626409805023954 124489109628847642 221910001670621710 194716270230965229) (.w4 296752349598878703 220230927844506 14566954981857434 313917499881361318))) (.seq (.seq (.w4 221875452992490478 101690422516318814 44544327996876058 147710881127401266) (.w4 267618796115008714 100700780431346994 108019361707263874 54959657867086598)) (.seq (.w4 303362862440711722 122659522277744050 246787513025889590 191479308056861166) (.w4 194997629301364006 204005180756790750 198657023055172942 318282183053742166)))) (.seq (.seq (.seq (.w4 252280295280543714 324474452093243426 92404432614231999 346432833136823550) (.w4 105068474396771866 247354191250523690 127159441118660402 190071933173307886)) (.seq (.w4 273525475545650818 279865293016243202 53559640220836146 295795679764223502) (.w4 288339659543353473 295798828209740697 225681588566169709 110693369902076006))) (.seq (.seq (.w4 54678200098425842 273671732148112178 190494145638371426 191901756749452570) (.w4 144612122423267414 147602433319706206 243546977365721793 21744712918696350)) (.seq (.w4 248617147735147490 282675035914444378 123505373099528190 29908762942965482) (.seq (.w4 147705971926042542 62705013082889418 67627436453070802 54678277365499978) (.w4 104921491984681682 267480218863995834 122659522266729310 141797011693834338)))))) (.seq (.seq (.seq (.seq (.w4 124490007433908238 138841335522201390 147145478925651926 190071791439387118) (.w4 202738208352707590 85360725032603735 244676510896948762 126735033947327942)) (.seq (.w4 136586082498052426 30368569275649890 143765962188462953 46517607652726254) (.w4 52285559876292110 129130393158354314 146024264567035214 145880464903443974))) (.seq (.seq (.w4 199501065659290742 244644587585474598 271696412137949354 105062401271727786) (.w4 248897609182414378 134341580106965166 141512470222930286 52846967855317478)) (.seq (.w4 236931937503084850 351845870142586 35678037810151438 190493999550636122) (.seq (.w4 204286690091800242 198516281253368950 7955445518500758 184583278602813558) (.w4 136590184217775582 39199795131517182 138562244321677366 124767651055699423))))) (.seq (.seq (.seq (.w4 224836210268768686 66220563842802314 55239470704167810 290700418380006426) (.w4 39204510919236598 190494145638371382 191901756746437958 198516281253368950)) (.seq (.w4 4155924179649430 145458256840036194 145878218635679362 92824432051982342) (.w4 52886554527598046 291400717117105589 48353671886082094 184442102926738262))) (.seq (.seq (.w4 145593174554121734 50313847534593162 70688981192154 2886276008845494) (.w4 202736791009567026 136590184298779774 79314832592765111 6408011862449490)) (.seq (.w4 70688981192154 233556333728571574 2891352846308646 329119059697926262) (.seq (.w4 184583278602817586 202736163888369702 248904613035478826 51865572067713486) (.w4 79341955487048166 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1966,1109270748059695483967511978129),(2144,2609342375764346794508292447243482211169878045),(833,1094415466813494143929356484666),(1313,846030336788191238445270996279312275874529718171020173324),(1314,73448163174090012789786641617209884730),(1576,344403144364563818028005354593849107947584),(763,18152677162746587218083),(1944,343042014836040265421394944424923563794576),(2048,1188499515036905659320990146656),(2101,326705303779901046854153294194432188735505),(1045,557134680311326050562934898752),(215,117667838980788394877834943771157131735160978729524808345035325452),(45,188589341896707013118505784014669620124478766238359583),(375,188589341896707013118749190270444715014102274401738816),(563,7892076919952837856390887331886554148606192148056021113969317274527551135657769609557419436903636650364268829508310436929562)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146016074070558925 124910321446098210 198516281271588530 145878635264413734) (.w4 254953447431311314 54679067688241466 199355002413192686 81424786833219622)) (.seq (.w4 28784598219165666 10063042087816718 191760675660306926 145594089204684110) (.w4 211477883069578 291959921750385278 184299909269750678 198516036453209210))) (.seq (.seq (.w4 198660089600606326 124910153953775654 304493152026927619 204427002366858530) (.w4 144295477033113254 143063464663654914 52706509437996430 291959926035644762)) (.seq (.w4 145594544596525694 190351904769516682 198516281253368950 136585975117185942) (.w4 198660089600606326 124910153953775654 329256636230698463 32305311800697126)))) (.seq (.seq (.seq (.w4 79346392094941490 236931937628914525 70383776891178 291406017021543410) (.w4 198375118563118622 136585975117185942 184583278602813558 138560513350897118)) (.seq (.w4 263533328715776863 66224068627339510 54678200103799246 190355139041758002) (.w4 191760675659126054 204286320725661318 59997397886897562 55522805373278382))) (.seq (.seq (.w4 233563120001817026 204005227988456738 232043405793627582 202877493981420865) (.w4 263570574649921574 1619703346697457 263541394464636934 184442287649000922)) (.seq (.w4 52847169573164554 146016340390907946 198660089600606326 202736790951761022) (.seq (.w4 268467244372168158 12183110790488526 263535295889080326 146016340390907946) (.w4 190071791439387118 198375719876892338 136585975117190666 198660089600606326)))))) (.seq (.seq (.seq (.seq (.w4 124910153953775654 17103922596513246 40328731445892338 54958004317257782) (.w4 250873465821004790 198373301797588510 305371352394831370 55242159333120969)) (.seq (.w4 92825691736443698 138556184121773266 101655844877307942 99011930528095054) (.w4 115337577951463254 127159436961450858 65836147256005922 134337714469406477))) (.seq (.seq (.w4 9922368749243866 352644935915510 40189497472519694 128005064424496438) (.w4 63690695224665606 54677663166039586 251856197460888370 294633934029129550)) (.seq (.w4 190493999649721866 204427049612285210 184301971030087302 32305311813670010) (.seq (.w4 4155924179648594 145458256840036194 298191365408233090 291397036240733181) (.w4 33847900709126182 220621764367602 268461107981518050 184301549976887578))))) (.seq (.seq (.seq (.w4 32305311813670010 4155924179648594 145458256840036194 31212349998175874) (.w4 65798153910687617 108440706617904186 190071791439387986 204286320725661318)) (.seq (.w4 6689129180007814 124765967428816886 305339273266661958 204427002366729178) (.w4 4155924179654310 305371352394829666 227365220044445765 55523634309833174))) (.seq (.seq (.w4 290696359636043298 144329818613423094 191619890926524910 204005180756792650) (.w4 310678011998180686 142505616869490986 263531898416202050 2886104213685726)) (.seq (.w4 198375118563118890 138556184172238114 202736791009567026 188632737889850494) (.seq (.w4 65803720248600070 305333840031064346 31177796824928210 7951794842836290) (.w4 184442102926610274 2886104391161350 145458256840036138 52885923204896386))))))) (.seq (.seq (.seq (.seq (.seq (.w4 144334053253127221 41560786954032770 42300705587396622 127157504033620470) (.w4 35537442294273266 8374750601347082 198660089474253718 198378610235217022)) (.seq (.w4 11370176629249146 263568293887679809 40330479535723761 198660089656448122) (.w4 8515736095134846 37233958518195278 142506024891778038 37937873485372738))) (.seq (.seq (.w4 184442102931066930 298997779890771462 145456006170613262 124626823489590914) (.w4 246326135861741534 54679720512789706 191897319920043546 232575483622759259)) (.seq (.w4 101654749537832382 99291975448464206 247352717873580970 102108189631384794) (.w4 227334271654759966 207802077794471202 109287103061757338 110692454887786330)))) (.seq (.seq (.seq (.w4 54677697540983718 251856197460888370 190071933130448194 184301691857081670) (.w4 142496838083483142 233559675393350098 70865781426035570 204005180756530510)) (.seq (.w4 198660089648842206 124910153953775654 127157504309104027 37367059707663534) (.w4 188658626801501182 298302050840543250 122512510019115806 232573048165565682))) (.seq (.seq (.w4 146015490143755098 190494145638373870 204145583237305990 198516281253368950) (.w4 299000962279342998 184583403013871118 11366165010910686 145594608986169265)) (.seq (.w4 33288820517313334 32300411110629294 198660089598771282 124626823478711422) (.seq (.w4 335421328339044318 232573104128852090 145881951019801922 10766841089171374) (.w4 351901734339706 291398058447011854 11332522696183326 190354580548028382)))))) (.seq (.seq (.seq (.seq (.w4 191901791116530982 198375118563120810 198660089501652490 202736790940882046) (.w4 503117887016746 39195586148631390 198375118580420662 3730606475908618)) (.seq (.w4 202736791009567026 138556454686626942 145878574995279486 42301130926489783) (.w4 184305226706264746 34833514247820410 184583278602813546 121107985917510002))) (.seq (.seq (.w4 108440689565047478 6407281873981394 329124716270129078 34832616592052274) (.w4 145458256840032482 13022029628249730 136587345330638690 330523561469575351)) (.seq (.w4 291397895240229138 12456356812489030 146016340537704462 32305307505726582) (.seq (.w4 298997036680020958 124910153900430862 30368281507463538 107315068734872997) (.w4 318568833409032858 268461202314175106 298156086403993606 7952065382515550))))) (.seq (.seq (.seq (.w4 191619929581096802 32304882303833734 3730606573027410 198660089520787070) (.w4 124910153953775654 254384301015597239 198515855911224442 30369746147287346)) (.seq (.w4 127157504000459793 493670018130010 184296898773320542 32305311813670010) (.w4 298193186487476530 145595665765437365 263538654498590170 127159462558632790))) (.seq (.seq (.w4 202877494199650890 3730606630573390 6409188754792754 130538476755816498) (.w4 202736790951757278 188631101508095454 184436536509277502 198660089501652490)) (.seq (.w4 38783551490724990 37233958518195246 184296692337017846 298997779890771462) (.seq (.w4 4971372203677198 252557230477738602 252592590996708674 48772770335367441) (.w4 252562294144696562 252588609629782170 0 0))))))))
def a9 : List (Nat × Nat) := [(1016,23386869885349273877506188692568316668339066904672),(563,280426568232894113396921681973627691704334),(1648,344405802881410046728240140684555791245408),(1907,859452389478692603535502905307286854355376881643134953524152001200139),(467,2843689415956958174565079069901561365833449498),(2169,10669126845242597582929847204044834),(1750,983000864679920115668443455634),(1872,5132006768937766839191720372207775),(375,306288029619976881050350721539348135256128),(2057,18819108452671200260404198282739135923669214404625),(45,306288029619976881050424558055238874538048),(215,1302350704466355029762961063953),(2118,314474553116563022495906766865),(1788,23203847604166730677122773869450705098782192173114),(221,10668889157428922199342313105498126),(2415,2799286996531209796484731825790990),(1794,714005266508899651911377991215490340694211097139889858429842485258244639741735892250094656739295224192246897862863360747648697073675)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142505616910916617 145884781308222450 190354580634804506 184301597378155814) (.w4 32305311813670010 3730606573027410 198660089520787070 124910153953775654)) (.seq (.w4 207521744330260662 219208737955581454 122092126991223794 344183898022415834) (.w4 291400850150594434 30328943783117814 190493999568061494 202878937240376602))) (.seq (.seq (.w4 2891172439332174 184583278602817322 52850910492036574 251709193533329446) (.w4 88320215105569011 100842853601715602 228494998423932378 245096013253385178)) (.seq (.w4 198375346213687302 130534134298644266 145458256840033758 103375497152370306) (.w4 6411237356011762 5000022912174683 124768102135826014 247073656829838866)))) (.seq (.seq (.seq (.w4 291400850177726338 70383781610486 190493999706604406 184301597378155802) (.w4 34836696636397062 198660089593135210 124910153953775654 5000022898940935)) (.seq (.w4 254386817924009526 228490990989411254 110834472194219026 54966899210259486) (.w4 245097860078047186 121815999329798746 128989062739074086 34832642190547954))) (.seq (.seq (.w4 136585820544896638 184301597378155810 32305311813670010 124910153949978930) (.w4 242811521313345574 141514274199897690 145594188056953318 188659662022972966)) (.seq (.w4 493811756112462 127159441294164982 184301597378155946 32305311813670010) (.seq (.w4 198660089475435986 145453390479955070 141482037108610690 222722832911767766) (.w4 60729456772192846 290703819951112206 190494145638373250 184301597378155802)))))) (.seq (.seq (.seq (.seq (.w4 32305311813670010 184583278602813558 202736790861057502 12314953570489895) (.w4 35537132793430026 127161996799709190 198378610315826726 4157380351038586)) (.seq (.w4 124910153949978930 123784808044364890 127165212570912746 198375114129745494) (.w4 198660089501652490 130509374889989246 305331044124005926 39205928209685070))) (.seq (.seq (.w4 298997779887620214 198378610371794446 202736791009432698 254072440159671414) (.w4 202736756711295562 116744848867560950 54965494752939262 263954853872864006)) (.seq (.w4 102248927119088502 202738307165523486 317437847301228502 72840629650838) (.w4 60734799879936462 54677697524465926 126460688695631942 190493999486409782)))) (.seq (.seq (.seq (.w4 299002650387748122 198378610371794446 202736791009432698 138558211328250998) (.w4 233558318090098214 110520687367491370 51871211375103574 240735341533143846)) (.seq (.w4 109286235478366890 144327980183260234 213712953462558158 37514226687869970) (.w4 52996557213992014 305329996052497442 195138336680641778 202879040318412070))) (.seq (.seq (.w4 32305487901300390 298861689557164338 198515856064581682 184300197218684966) (.w4 92683080417381854 57357975138177030 243547892310935698 263953161677117314)) (.seq (.w4 92679495384507778 2603757658771382 89445247418827742 199499618204720130) (.seq (.w4 190354580634673454 202878889994950058 198375118563120462 145458256840037898) (.w4 124486120405669506 335700183425421098 145596872368391386 127165187887930274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 233557639415801382 32305311813670182 124910153949978930 146018943256039462) (.w4 136588470585855566 341647551518447142 55239814274551314 251860221668429274)) (.seq (.w4 35685846146285822 34839758945845602 190071791439384190 32305307505726582) (.w4 184583278602813558 145456422647041502 89477695911171714 352219543446013))) (.seq (.seq (.w4 30047722470704114 335739764768706078 125751675412482026 198375114273921518) (.w4 4157844149833170 124910153949978930 202736790953591898 34419594189312054)) (.seq (.w4 35681396442203098 127165187960412086 198375114273924646 138556184123343766) (.w4 202736791009567026 335767201001706622 237222517810332617 4157814142599242)))) (.seq (.seq (.seq (.w4 310718822951100722 1907186843582501 17240610792210446 335733159109009498) (.w4 310681989192951334 39198120091387122 190354580627849334 198375118563120422)) (.seq (.w4 184583278602814358 136591919484702174 253083919146225718 51863433173994406) (.w4 291400850178774914 126734123329586658 16819463518624670 141520467471440174))) (.seq (.seq (.w4 222442693720738046 195138336663209590 191619890926523714 204145583237305990) (.w4 198516281253368950 184583278602814358 146021331204509150 263539022764805622)) (.seq (.w4 141483454498541574 254392006130473754 294633934050493406 299000777596534858) (.seq (.w4 244148169879787022 226799405285050553 211741219923105718 125897132990074398) (.w4 294633934055086858 34832607828318670 190351290761023102 191619890927441322)))))) (.seq (.seq (.seq (.seq (.w4 145458256840037494 124486120405669506 190495708945256014 204145583277545966) (.w4 79870893506107014 102394071235234854 136588461966300710 52989066893236403)) (.seq (.w4 129131088757982170 38776380175751094 290697149935846930 263533624938796930) (.w4 233558266498189102 191619890926523682 191901791116531018 198375118563120810))) (.seq (.seq (.w4 252274101988819862 298996925134604782 44547227019843086 202736791031713746) (.w4 125891935206215734 191480532150980510 4298727730255166 220923198668083238)) (.seq (.w4 211387726241937 220888121757606038 253116898968412278 222439949003982066) (.seq (.w4 70587398866929738 146021232380152302 198375118563120418 198660089501652490) (.w4 202736790940882046 245941863077089066 55522642203183954 65239301325654486))))) (.seq (.seq (.seq (.w4 127159441118530790 141522073789172563 188662586929913170 330381268984071006) (.w4 60730921545436746 54677701819434530 251856197460888370 190354580585253714)) (.seq (.w4 202878889994950058 198375118563120462 198660089501652490 202736790940882046) (.w4 245941863187058694 74381439872731982 235246553765185586 188659958218823410))) (.seq (.seq (.w4 35676968349926522 65234937827888658 127159441118530790 198373301798507842) (.w4 199534978740196874 230741150182480569 204424979326240438 54679716180727462)) (.seq (.w4 190353266417538946 117166654324807302 66822808534582818 43984908368418925) (.seq (.w4 66783922096115258 107597187894681614 100840079037629986 199503075784859718) (.w4 264133486005784530 0 0 0))))))))
def a10 : List (Nat × Nat) := [(970,37388675490719834112591623769270362176),(2453,1307303069492333806990557200415),(1875,345768760037625143950251142244483399393402),(2207,22931495394359836412495972698117365777),(1569,577169076731992263184942515416583184441355),(1037,42207552913472192225695923292647039040),(724,42373706450085019488488320804263796794),(474,347129889505306421016815092782534021464122),(1876,5268425301356440945856386329714136709375545184969276977990100074785182471854173937717034657142602932237975060258759054049291)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195138336765451601 202879328081220902 184442102939587918 299001022410069510) (.w4 184583403013871118 41138591687577054 188659142203868370 493884769371294)) (.seq (.w4 291405054948872234 184301696091884394 32305311813670010 124910153949978930) (.w4 199535026038181926 32723641558571417 40322216154959486 60738308661510198))) (.seq (.seq (.w4 54677701829788714 190353541313929286 191901756744865062 198516281253368950) (.w4 198660089475433366 124910153953775654 48489821151662130 198515855917392358)) (.seq (.w4 38915399749114743 493670254841374 264096626483207030 184301696190976050) (.w4 198660089501652486 202736790940882046 312235598228852578 268464054172454418)))) (.seq (.seq (.seq (.w4 130535706226657742 124765958921847038 230743001491906630 115482524691274714) (.w4 190493999566621174 184442102928053894 198660089501652486 202736790940882046)) (.seq (.w4 121847197933178722 3029839789232053 40327047847936074 55520954245513270) (.w4 250873465821266934 184442102926609950 298996920897312262 184583403013871118))) (.seq (.seq (.w4 125891935054040542 5425920236523422 34832608099237890 230742919713459838) (.w4 191338458791218086 198660089661822642 124910153953775654 220888843211542431)) (.seq (.w4 494859708859514 142497795785687886 250867311306410930 140668788403146270) (.seq (.w4 4159815507971462 190493999649722210 184301597378155802 299002852247016570) (.w4 184583403013871118 138595697813687774 49895882797947365 3027000728685966)))))) (.seq (.seq (.seq (.seq (.w4 250164813417088202 244956276526358598 92961563019512658 233558266474864042) (.w4 202878941535606054 299002847938942286 184583403013871118 103375853697699294)) (.seq (.w4 247315357111095138 291401318327321882 124910476005938726 202736791009301622) (.w4 221317905085861938 228741809673537142 49864410321453162 141513097243069966))) (.seq (.seq (.w4 228777783131049398 268883320161246070 34693094651006590 145600355619772830) (.w4 77196365739002866 37510481392895522 250163962946585958 199503075784859718)) (.seq (.w4 195138336765448242 191619929580836134 198375114275231366 202736791009567026) (.seq (.w4 136587886491276414 144330750466001786 267615965600321543 146019372698377238) (.w4 136626730276687658 34701834943795001 184583278602814358 78045561342365150))))) (.seq (.seq (.seq (.w4 229615048440744054 55524158291117618 303367251902142854 248616529390280878) (.w4 204286690093241638 60202923874651582 289710905319952213 190351909158850398)) (.seq (.w4 32305307522766250 34415948937503026 43418797237669438 198514039146222834) (.w4 304067588362966138 32305440747753594 124910153949978930 139233402651739090))) (.seq (.seq (.w4 4153012313982294 42011465541293166 195139655178061486 198660089501650730) (.w4 40327047856198782 127165213492051982 198514039293416566 17103570433578106)) (.seq (.w4 7954453379622626 190351402344448082 184583278602814358 39202620139736542) (.seq (.w4 34833453968723770 202736808235962210 184583278602814358 40327047849508918) (.w4 144367107419999710 139263702817640213 237182257929850886 139123008042370138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184583278602817658 3733500415675870 289715840117571702 493631366305010) (.w4 184299621775639542 198516281208804474 124910153949978930 233561109950930987)) (.seq (.w4 138243803688539782 34696247037861918 184583278602818986 298865373516369374) (.w4 124910476008689298 198516281253368950 137157510834456535 70580913442849846))) (.seq (.seq (.w4 146022731343013398 198660089660380586 40327047849514110 146055957280263646) (.w4 2885361193254949 146019325448884186 198660089501652258 40327047819236478)) (.seq (.w4 127165213492051982 198375114273918982 146055957280263646 146015275169025881) (.seq (.w4 124910583540162602 190492358889116798 147989220981252139 30891881162409514) (.w4 128292221517110090 124906984135138898 136871732311559710 344637111645309474))))) (.seq (.seq (.seq (.w4 141936207611371085 70688728613686 344599736717222122 184302868502216930) (.w4 138984083123539486 91272781778977846 136591919619051538 49860712654377046)) (.seq (.w4 273102730617488182 136871732311557806 111263624507004546 248616529203897946) (.w4 50744199058105406 291398260310474762 291262299012538470 184581027979006006))) (.seq (.seq (.w4 144330174983115894 37932994530055462 144751292197703474 147145212530073642) (.w4 344599735767376902 298996882065129574 124911648549574138 190492358889116798)) (.seq (.w4 147149885395111730 228878797842355842 126596036030829962 147988168432363066) (.seq (.w4 122944686587711594 304494856928693674 190071787034060310 204005227989636422) (.w4 7951756273717362 304808402435378994 12178192942956877 296885939991677470)))))) (.seq (.seq (.seq (.seq (.w4 319967214631456250 320107724654183222 304771027512665042 190353042903204066) (.w4 37933170657398238 324611019048816754 247495950813692770 138983894128989310)) (.seq (.w4 88460981737068162 304494852714333738 204427002366724090 304523457184470694) (.w4 244819748209494945 248615459783249322 130963545400477202 315043584368910798))) (.seq (.seq (.w4 125890192298938306 35542935304601610 291828074875789550 291262281797933622) (.w4 247495950714610134 136871448840572982 195141368932798582 202738577647277478)) (.seq (.w4 184442102921238186 147145212475674142 148381339664717094 43428104437826914) (.seq (.w4 17663540665320618 299002422750418162 146054140496123406 200341161175093049) (.w4 124905751599191330 41139832969041418 335413129195357362 16681573650333814))))) (.seq (.seq (.seq (.w4 41593685229117910 32299268611703930 198659857821795318 195138336732681738) (.w4 184442102921235934 328420934474703611 184301373863034970 304520987424785238)) (.seq (.w4 304489552579864085 138988214979202474 315045388274569010 233558266533060650) (.w4 147145212530070822 39197809917142022 136449219195899322 232008535082736538))) (.seq (.seq (.w4 123780813664491990 202738577721331166 247602041874355882 236938800887435106) (.w4 189222603402052698 190347510985326630 298997779713294454 40327047989368334)) (.seq (.w4 189262366205349342 142218017344127169 1337528154132506 32305062528221266) (.seq (.w4 198511458009022518 198660089475437690 237183628024419454 137152631661200614) (.w4 189262800090633474 0 0 0))))))))
def a11 : List (Nat × Nat) := [(1757,10669126845242302277397580173664290),(1898,33897626354633027780803564372272226315),(970,4564047301113261000049128746098752),(427,2810223325735017711130324610829974146640511040),(1797,55500421180030614574822295872020799565),(1025,345768760037622668070172603006382012252256),(501,87401892885749948879399934478261002256),(1037,60154747411216844237988288605945700411),(2165,10669176374330218663094424898740283),(118,7342811670243280880018431859449898),(2163,27085596589656792200523738687085977617),(2058,345768760037588004840791660999994438647872),(2238,104502245623218886989984497821316601392177534354311736481058127930),(1344,1772753905752012280294645875356308806848230400842869421411638739984388)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 188659653431727361 184442536657355898 104780728773022979 89300721766438382) (.w4 129693819660868182 233563476386189174 136589475702970022 102110680836415794)) (.seq (.w4 493811893076946 184299621775639542 184442536657360390 267903487914189563) (.w4 34699347995070066 39196737199872598 32305101353719074 40327047849508918))) (.seq (.seq (.w4 298996920884205066 317190926336202254 7951756155224101 4161434743017438) (.w4 198660089501652258 40327047819236478 317192743120342494 105626150128650713)) (.seq (.w4 127437836605525454 237215761887461874 138275928784306282 139263702666514270) (.w4 188668217744106294 492639223350394 127159436999197686 204004841442448674)))) (.seq (.seq (.seq (.w4 122658349827954346 32305311813668650 124910153949978930 128151570134770427) (.w4 130395681704313822 91270672951480346 191619933815905118 124910153949978930)) (.seq (.w4 226665058786645251 11470459753791686 38914188261130594 191760675485983542) (.w4 184583278602819206 110556883384503774 3738741187743286 138275765605040218))) (.seq (.seq (.w4 317156179999657750 341646865260943630 112803706167826678 88314794780331042) (.w4 97462387973884122 71709635166406194 100699341629229050 287740872380713790)) (.seq (.w4 251856197510176838 195138336765453050 202879040318412070 204286651426870950) (.seq (.w4 198373658216830070 198660089501652490 137123113504543870 123639165891052406) (.w4 232716517491809178 190351230491232502 204145952604886442 17663823981514538)))))) (.seq (.seq (.seq (.seq (.w4 35676968368018674 198375114214940762 198660089643341322 101305421644371070) (.w4 233132600798285405 298997779883163766 188658661294282254 184442536657355898)) (.seq (.w4 135882159140279555 190353227713810022 124910153949978930 317155020557165367) (.w4 127165213492051982 198373658216830070 38914264590689018 38779698884345974))) (.seq (.seq (.w4 215821730848473287 134896970671653118 37225278398599030 317151945051275618) (.w4 71848676099821090 343619449342463450 298997779999296318 190495318171915790)) (.seq (.w4 202738208352701918 315080220492895358 246509933636167149 54678328900914086) (.seq (.w4 87615114539502026 190071787052148422 202738577709536582 101299339937519274) (.w4 21748273674918809 320117242299875798 191338424532926690 297454868655707462))))) (.seq (.seq (.seq (.w4 13025770401240190 248620948782097207 291265631991300698 30473662708130614) (.w4 101268175891144966 191619929621335582 148270687218240990 202736769479151410)) (.seq (.w4 295057216230297339 247494374570922094 94512132127270154 117589755789117986) (.w4 112807958338804394 88314794826861826 57353904603205258 127298744044030098))) (.seq (.seq (.w4 100841496391518202 251856197510176754 233558279382699770 190071791443842338) (.w4 124910471771133254 204145583237305990 138982438130882222 202736842633978618)) (.seq (.w4 230039802487874566 24558895750123254 217241616581302 144189368880010482) (.seq (.w4 32450227233986178 190347511020197458 183179764788171894 293232683962246463) (.w4 218108302716510298 63549996231890549 291266237289664246 126318550851200318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259034131303041698 97181200715291034 123639749737252570 55522616392878802) (.w4 105485971137956398 269449023458839466 190351230491232502 202879328081220902)) (.seq (.w4 184583446006797990 30051622143857782 202736528960979174 85500615357599262) (.w4 144188775977780786 127441581725649826 191760671197823310 233140708700163950))) (.seq (.seq (.w4 292282207668215922 85638965760561153 8092764530479086 335415233813614386) (.w4 126173123317009926 134765025035880438 124063293668133818 11476781838568998)) (.seq (.w4 292241401018909018 70383786328118 298996903834884150 130956630202066022) (.w4 204425013796871406 184301374041036454 8093322683157918 127162507756900206)))) (.seq (.seq (.seq (.w4 327856866727529302 343051624345314102 184301373969341678 8096896095948190) (.w4 324476466431070062 76353688840215791 123923221953580994 10210054558390706)) (.seq (.w4 3597775992324394 134762976524173402 57353080168844938 71848676209789074) (.w4 343619358931095002 30047700967167874 148271120967470842 190354580768629498))) (.seq (.seq (.w4 191619929580836134 191901756684178762 136591356880426626 142329627665436758) (.w4 17522339270303306 51589421949885354 198511286108488874 198660089474253718)) (.seq (.w4 268183857937618046 71008013729863082 51307981318233002 272819752457408454) (.seq (.w4 48066033558949850 195138336589022354 249176709012854402 184583278602822394) (.w4 51341585976462814 39340489538610317 248614055275204410 202739479706149178)))))) (.seq (.seq (.seq (.seq (.w4 184583278602816982 39618872166910830 40327047850557450 127165213492051982) (.w4 198514039293416566 34699346848617594 37939423989008634 32303254461023410)) (.seq (.w4 184583278602813522 9499820472241630 9535143078985870 142084735860146282) (.w4 125892150867336090 34841627391108818 32305062523511130 33712261495726386))) (.seq (.seq (.w4 198514039146222834 125897114826675322 34832607828322002 71005866189328166) (.w4 124910153949978930 148408838992600303 136593684860571386 188659631817818114)) (.seq (.w4 124905609690023034 131069739408365066 325602760339458006 54959657879669670) (.seq (.w4 260155358266329022 65523241582921370 191619890926389798 71005866257618250) (.w4 298156532038863726 70581849852547094 136589544280104174 127165213492051982))))) (.seq (.seq (.seq (.w4 301074238738207862 124342853104373322 4300746175749018 249185337549986062) (.w4 204004940229973282 1900941978048130 35676968368018674 198375114214940762)) (.seq (.w4 136445083179095562 124910153949978930 128708227799229179 42573612104351782) (.w4 298997779887625506 127160132684420622 17523391695716839 76917381977148922))) (.seq (.seq (.w4 141377878800801214 130394345969091046 97186741458114778 77619755029302094) (.w4 54959692159976678 105486911628183082 263539109813226410 122660944046000982)) (.seq (.w4 40322559752340914 291398058414374966 190354580617235310 191619929581229482) (.seq (.w4 184301971040179878 198373658168726650 198660089501652490 329221736340853886) (.w4 142363556570923130 249466331484852246 9615546849774 0))))))))
def a12 : List (Nat × Nat) := [(1344,10668951067127005817683430852747295),(63,5801160363202769182453012988379147),(49,7018253503107395776030645584093195),(719,23204159866326418109506197812283735146228571963450),(1428,1375102917272700925503978853725156840450178145532854912962677656977439),(1549,10709426741955767121720627895156750),(2076,5776255089789330617019972231482206029791461387),(2058,42207552913472190971285801083005894720),(2126,345768760382480582920918680685682791424096),(67,48048472168759048079397358852676087700571878948875),(465,4564084439314476563064904041619600),(121,2905882450341135137146070025804393547180447980702400626700),(364,190085919740593531579510584800885846398030087786594362),(2238,57450689488730586469157955533930810916899688101808634874818283597797620203531)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 184583278617764145 71009602809040350 79309999871728554 68893094570168102) (.w4 222302449973267898 315044611016171014 195136305260468494 204005227927377318)) (.seq (.w4 247068550090921602 57352379873167330 191902027201711178 190072169396507942) (.w4 55243039841520078 79273967184710450 78183838887251386 191477190546496570))) (.seq (.seq (.w4 247068550016996678 226806049618593762 202738165530561962 251852812807375906) (.w4 3733513358382506 42718355749306490 198660089778211022 275460024379053182)) (.seq (.w4 136308438663503634 68892574783180382 339814421814387450 198660089660380454) (.w4 247068550016996478 79280005783291874 248616937285553594 92123078048422542)))) (.seq (.seq (.seq (.w4 127443982722469366 251852812807379822 122655897333074618 104921964570026746) (.w4 190494046874043922 204004789913326882 130394346246282595 118293447619579854)) (.seq (.w4 191619903811292726 32305311813670218 198660089474254758 76318514170762366) (.w4 42999728788802026 207806488923015374 290699129974099234 77201640032769542))) (.seq (.seq (.w4 223844996093512778 191902027201709662 190072169396507942 55242799403178254) (.w4 202738307182562098 184583278602815398 77800221543902 44552153448910330)) (.seq (.w4 136308421475369034 68894610597678686 315044610844335458 127440744298515714) (.seq (.w4 51305276513912338 202878889994949922 204145913938515622 299000962342784470) (.w4 51337810832987662 137011945679422325 17670141863862586 41597228736385078)))))) (.seq (.seq (.seq (.seq (.w4 184442433639089274 198660089501652490 148376073848951934 32300402761597126) (.w4 124910153949978930 37513061761125918 315079932686176054 315042441792397673)) (.seq (.w4 339814554841455514 37233958518201198 492914082251766 202738165431602434) (.w4 136587899375916150 198660089501652486 117200709059810430 204429493477508789))) (.seq (.seq (.w4 260720162759874214 271695823778683322 32305062635962474 246366606400626994) (.w4 71009607202837798 204005180756530510 124905751599194582 226341494242219530)) (.seq (.w4 41169870844004874 31177539388644594 304772788453573006 495546921714846) (.seq (.w4 291400188750923314 195138336666361322 184442102939457190 298997779890771462) (.w4 246364785321383438 267473291056187362 304809343081188766 248617113276457145))))) (.seq (.seq (.seq (.w4 225676335958402494 123786225516879402 202738302834775330 184583278602819246) (.w4 190495708943420894 191897732413725166 96622511499974314 142217991570627827)) (.seq (.w4 34840682637889078 191338424678944402 184583278602818886 92120207983480286) (.w4 223852589628589990 299002981088566514 246364785321383438 260758509225969634))) (.seq (.seq (.w4 188664283251015717 1901186613975630 137155204344774670 104922973815774450) (.w4 127438077077293754 247073532156511762 109432698182506370 267480854473017502)) (.seq (.w4 32300819202248094 198375548073222450 190071791439387118 191901791116529118) (.seq (.w4 184442102921238186 18754837039876066 16537305569362462 127157624556815158) (.w4 249464750947507018 233561466443996746 148130624005934558 117205330455756882))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147852232710366569 349666131742361834 144752318675355462 130960409773019250) (.w4 289855606019036802 42714817750572814 147986806908191718 122941748916068106)) (.seq (.w4 254246161927048618 130965533896418746 71005874836147458 148130623995318390) (.w4 127165448717440642 249464750947507018 233561466443996746 117172847679442962))) (.seq (.seq (.w4 295063644677706878 349664757352304746 148127364122480094 349703661213257522) (.w4 283526040604973977 130966903991371590 117172847674990154 136872840391496998)) (.seq (.w4 60415143699353618 222301204452806078 117593694366931214 226664663633168286) (.w4 66225726614997902 54960937795520974 77619235338257954 55524016594028050)))) (.seq (.seq (.seq (.w4 303367342191090542 247213440705568178 91412574361295706 195138336765448210) (.w4 191760675659126054 204005180756792742 71008292914140494 147149885313453866)) (.seq (.w4 301675317188207622 124912125433682810 68650896983658614 282258140423718293) (.w4 143492050736055790 80863335787863010 115059783796332570 109426813933259910))) (.seq (.seq (.w4 128143177563309618 252702323025185718 335173915692572038 194997603536277022) (.w4 191901791116529118 148269110983595690 335207699928646710 129130401829294185)) (.seq (.w4 68613522352448954 124910334371106930 51302991499300650 324476466440642602) (.seq (.w4 73821117337275650 191338458839319142 335207747224147634 2885374077903793) (.w4 198798422049596859 43849956403781718 123638796452565098 249184014797969678)))))) (.seq (.seq (.seq (.seq (.w4 194997745265741246 184583450313035230 136871732345377910 1485196705109634) (.w4 123638465661042690 42997688564393498 190351965074948726 124910368691656106)) (.seq (.w4 16818991116517466 191475605749144351 204286651438535998 63546757899525091) (.w4 251146716099317494 101682841842811038 90146134530007186 217090043481627062))) (.seq (.seq (.w4 190347708566805278 191901803928818982 127158487711684266 136867304157416302) (.w4 231727085750261378 251146643054958619 16959956196327438 236096029677388986)) (.seq (.w4 217096464408061270 124911592807924514 130956329723040894 191903109600975886) (.seq (.w4 246367199110043306 71005806156780838 339782107511459634 42609187320955498) (.w4 18794959472362013 128008246936797986 248616147126001070 195138336563987642))))) (.seq (.seq (.seq (.w4 124910471771002174 3172222232893094 298721506072658770 19880470703446906) (.w4 292383482841604334 198234819175062070 29915832383250518 130962858132183310)) (.seq (.w4 61716496143162382 105063754186425906 194997745206894058 184442102921235934) (.w4 117165524698861686 204145583277546330 303368278486750854 109425675750803426))) (.seq (.seq (.w4 267473291076377422 190497031743016350 202739479611117354 32024720592708614) (.w4 125899950711701514 273805696279053090 186830512595868490 249183435015658362)) (.seq (.w4 124628674609614270 202733917618901110 247212916745506314 55524278562791854) (.seq (.w4 127300006929964466 211741219923102606 190353266417540586 71008292902344326) (.w4 252731438624874538 0 0 0))))))))
def a13 : List (Nat × Nat) := [(489,6420201103560324276235),(1930,66469432128589130161209768253448077328),(364,2832500928243009044054355366836589200876871744),(832,42207552913472190897309663706602799162),(487,42208100590525879497157920515456303168),(2381,128153553204417190661857327),(2414,15895369212579305611250882332378587144425752870923),(1735,203241407616333754047856980259592104067025110084165480796783779851),(1784,15643744294798763868200),(302,1873920348789138854158844883781047209535896812899902091690024601001995),(1914,42207552950611300430631910640882090048),(1795,190085919617939432988200639714070404073431425369047104)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 324474770026860329 336301116021511846 340521854373796638 202736163845118394) (.w4 125898154400257150 8663531253078858 283524541819067290 291262281797932566)) (.seq (.w4 225673475536520378 252698157126196090 55805362725653390 251856197284333074) (.w4 55523376652033514 68613268886331822 148271120947154442 233562703181972914))) (.seq (.seq (.w4 190071791443842338 124910471771002174 202738208353752710 184301374041167530) (.w4 324474769918727290 123497668001964075 30899384364108322 55523960760501962)) (.seq (.w4 246082704680486426 188659928169254438 1901006249854110 102254678053158926) (.w4 204145913949785630 198371669704512630 198660089501652490 246786963371136126)))) (.seq (.seq (.seq (.w4 260438495561843674 329681987115256054 231023372550475802 202739479549248946) (.w4 124910153949978930 71431806827174810 289290126093815594 198660089653301106)) (.seq (.w4 304036988714947710 298997779975307382 34411374784222734 198514039146222834) (.w4 49610537058800762 345018457646105182 148412021668249686 40327047856590082))) (.seq (.seq (.w4 198515856061563434 124910153949978930 145040042845972047 221312589084168030) (.w4 59330139477449102 54678200057268686 251856197458135858 493670254841374)) (.seq (.w4 280989982608926286 190354580614093670 191760675659126054 202738208353752710) (.seq (.w4 136587912316393130 184583278602819078 45958019499527646 129689722257483350) (.w4 298997779877662350 345056949030557198 55524781089433269 304066558674800478)))))) (.seq (.seq (.seq (.seq (.w4 493631641558038 198375114367894518 345018066776294294 198660089512264666) (.w4 243521290356331646 127300900065715378 38781959384539290 3737951152705054)) (.seq (.w4 190489524397604938 299003024049772198 34695602834970126 341647174395143499) (.w4 55523376605498406 145032702696957638 195138336779478346 202738199750841666))) (.seq (.seq (.w4 335909037951880658 345300490727004749 144893223552877658 32304882261102618) (.w4 124910153949978930 243409182113832947 89167448897554682 310682361982984178)) (.seq (.w4 35685781876450902 117174488168603286 68896624986883290 124910153949978930) (.seq (.w4 21753452191384538 131242069720106210 190348511819140982 225679276794547678) (.w4 294354151360367654 117171546230170030 195139655150673906 71430462422324518))))) (.seq (.seq (.seq (.w4 78045823247159082 270429581624154510 34692854114619002 39196479281633870) (.w4 61153778117967990 55806638368301146 105491614600726058 90575060201840814)) (.seq (.w4 233555427555481790 204004940225648042 184442102939588226 32305307461158894) (.w4 124910153949978930 33848549484299699 41728684656886778 184297074866720822))) (.seq (.seq (.w4 198660089501652486 298610824743687294 295906326711182929 148412021574926422) (.w4 198375118573216038 198660089501652490 146051387366511742 4155975787027689)) (.seq (.w4 248617229323403386 71430462470561586 124910153949978930 345018066797763819) (.seq (.w4 124910153949978930 43428047812527066 4151835638961394 148411931463058622) (.w4 184442433494132302 298997779890771462 345056949030557198 188659142174252053))))))) (.seq (.seq (.seq (.seq (.seq (.w4 493631366300830 211743432004928502 251289540906649106 195138336650497594) (.w4 204005180743423270 184442102939587918 298997779890771462 123078745522116110)) (.seq (.w4 80860573202095002 108019361885395054 123084191642879530 233561810083978138) (.w4 202738302830450090 312089719661234158 195133586353235590 198515984745300886))) (.seq (.seq (.w4 184583278602818682 78045960770784734 270429581624154382 195140058962271130) (.w4 204286651438142886 335599130347343819 41588913685726378 198511458009022966)) (.seq (.w4 184583278602818682 39204733455928798 129693600694468726 128003277779307182) (.w4 124347500274584874 267902036345423726 38073830985898906 41588303631549514)))) (.seq (.seq (.seq (.w4 492591978054778 118855774624220146 109425280602410094 55811306919626346) (.w4 105486628076979738 343619835895679914 122659522266729310 233555427683798606)) (.seq (.w4 191619929581229346 71428074410546510 198660089656315690 300089076251300990) (.w4 142363556533962226 246790790349393842 198660089501653486 144893670341940350))) (.seq (.seq (.w4 294889382802955870 53551917913279994 191340202705355994 190353408280302918) (.w4 124910153949978930 123083147941421247 330244830804517054 300126673237377130)) (.seq (.w4 37508896526240754 211748422536463438 233558283872836942 190071791443842338) (.seq (.w4 202738208352703910 198371669704512630 184583278602819082 252280295280938462) (.w4 142356100483817775 299004325468114866 38812174369363470 269592900543650713)))))) (.seq (.seq (.seq (.seq (.w4 38070837108477562 40322559612622066 123497161064513590 291405200977757170) (.w4 245946674496603954 67627436298672002 55522616391830278 246369136049195942)) (.seq (.w4 128848913860856670 190354580633887022 191619929580836134 184301928080414342) (.w4 198371669648675962 184583278602819082 145072865105874398 501452511585549))) (.seq (.seq (.w4 53551918073453902 142782543607301470 146015275351741550 246790790349396890) (.w4 191901756745259502 198516281253238402 184583278602814358 145037680733785566)) (.seq (.w4 100841917470122299 4294596015884858 292391244077141434 198375118563120770) (.seq (.w4 184583278602819082 292425015413902814 295906326711182929 131239011416342634) (.w4 195133586586407034 32305311813670010 124910153949978930 55805633458774135))))) (.seq (.seq (.seq (.w4 263814090607364906 79167648490003814 108019361854724366 123083096434607658) (.w4 233562995445930906 202738302830450090 248586723264366574 142225761346461118)) (.seq (.w4 40322559612617786 35536230842434494 64818506368615414 67627329026854430) (.w4 54959692208213030 105063754232956458 246368517725168046 122659522266729310))) (.seq (.seq (.w4 51303240748043854 190493999649723910 202878937240376602 184301971030087334) (.w4 51338167209889234 91278919263388525 320921085048588534 183179622897877914)) (.seq (.w4 320785703224018122 320538518435864930 145037534727177438 246790687253139562) (.seq (.w4 184581027943224610 148269123850015862 202736872563739110 58905560289288295) (.w4 55523376605498406 349279099364124358 0 0))))))))
def a14 : List (Nat × Nat) := [(2058,5152289174007835802894246057934912),(364,345764273467164189947967450478418646900800),(1030,42207857142186188765934938934654148666),(2277,1434519101712222421776487737763339028920492199810378612747),(2073,1557204058861606325093546974757569113284712207230014275615),(2481,856077048707469461236434870506505880388112886117496000320461756383246)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191479308056864453 349281448804685082 279576010624148385 3599464144896866) (.w4 148270755947549782 42717824312348690 320784453548970090 247488211175416730)) (.seq (.w4 279583909237040838 184581027899180530 130960474329649270 91275954819012226) (.w4 341646968374103542 79870339365932070 123084191642879530 233558382650531594))) (.seq (.seq (.w4 190071791443842338 144751227701761446 343584300324687726 233562767747915842) (.w4 144751227701761318 252280294343939714 291860553512067174 262239084304081977)) (.seq (.w4 236096029486163466 274509946529977874 52681462238479562 335313918903387550) (.w4 274518927413420242 50320376153969826 325033231542191370 43136905754510834)))) (.seq (.seq (.seq (.w4 195140059058741042 184442102921235934 148127681843234798 326125193841938550) (.w4 8806051207515678 274509946528923750 30057372990899466 326336122768131262)) (.seq (.w4 74527485899901869 243688544016600614 236096008011320154 184301597378155814) (.w4 198797889339986038 127157512864439055 322363548627180302 247496831425782850))) (.seq (.seq (.w4 325033231546390446 147845803161486526 184301373967243758 148127681843234798) (.w4 138979517560852598 233100797825589350 1901186788164506 8806016747241486)) (.seq (.w4 184301550115160166 143452821468681338 46514433676482326 211868611969726) (.seq (.w4 198234819261170670 126318031430948350 97463676420950690 248897467332757042) (.w4 62423538105126430 76920465647142418 91694307005894658 79168674987975450)))))) (.seq (.seq (.seq (.seq (.w4 109433823434316046 77619162277284862 123084191642879530 233555109735632834) (.w4 190071791443842338 202879040319853886 71429899771909454 202736876853330774)) (.seq (.w4 136594573686808678 235208776477773910 297450019536576750 237919187359832954) (.w4 194298301151644322 107462510660226634 191480480635493194 204286320726054206))) (.seq (.seq (.w4 122656653172213742 61717269242120718 54961616406906754 105484450567359402) (.w4 141975128416524478 125756288165677229 323175801134716226 21749531853259002)) (.seq (.w4 198798422049589451 21753019438014550 130966659171818362 190351965074952130) (.seq (.w4 184581027938506154 138979186898179190 343614458511298678 54683641901680622) (.w4 230145310588865446 81846252064934058 204004940229975558 235215781457499778))))) (.seq (.seq (.seq (.w4 493219049445326 247495950701500470 95779121543319466 124347500274714934) (.w4 270435311135819630 97183567433374538 61715452479868210 59463867410877478)) (.seq (.w4 55804280370562666 105486628076979738 343619835895679914 122659522266729310) (.w4 138979186764484174 190494033969224174 204425013798049086 184301374041167182))) (.seq (.seq (.w4 148269123794179194 289709685566805634 40929326923452202 76057475226705) (.w4 53551480017721542 29908028559787358 20448930943271518 296608657034248606)) (.seq (.w4 82968677218589290 309274245082457370 107460985954961202 100701089675417474) (.seq (.w4 74664534017378178 104921491984680466 90567698594466730 223143808354687166) (.w4 29908054177677778 246790790299589498 190494033969224174 204425013797786906))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184301975325054598 136594638201620462 51305001543599242 309315717217067050) (.w4 16828603171152993 322366649797246978 123645384683619110 78750147487271146)) (.seq (.w4 191619933815900730 124627570858593758 45360179371246566 21752547116515330) (.w4 226805985350320978 55241141438450722 263960845348309806 148127681865123006))) (.seq (.seq (.w4 124487937121260970 291823041270974446 130957304547053354 51305001543606870) (.w4 109327746264145962 280147022439194373 29915832384422506 269586586908040058)) (.seq (.w4 64817844787154358 211747056927444510 67627436298668746 54959692208212742) (.w4 105063754232956458 222860937628818866 130957304610753950 190354580636508758)))) (.seq (.seq (.seq (.w4 202876901424698662 184442102921237838 291825369143248878 147145212611069362) (.w4 264771839270921222 263955970663714162 148132921720379662 194997590651376930)) (.seq (.w4 202736876902618758 108018202291146250 123083096203791398 269692738100204838) (.w4 211747804070616558 55804082790664906 105063754232956442 148273745147403710))) (.seq (.seq (.w4 55522805373275174 309274386858844590 71425841127687306 190493999649726506) (.w4 202878937240376602 324474769918727502 138425363713400875 184583278602817318)) (.seq (.w4 272967141798809054 71850853714827646 272998337027314978 119839657191475641) (.seq (.w4 191621776472738610 312089345804309834 33707859281777906 228910613702705166) (.w4 51302695104225370 233559889963191206 198373220187706486 198660089501652490)))))) (.seq (.seq (.seq (.seq (.w4 91550795000910974 242001961744246083 120689893331900414 121669523689118266) (.w4 111960114510104958 54959692248057562 116182002928651194 94797201845590946)) (.seq (.w4 80300978544904670 191477190533519222 194716167210997030 204286694376543878) (.w4 59472014937624146 91553466675955242 202738161136641162 77060682568275226))) (.seq (.seq (.w4 263363365014937174 54679587498429350 190491890715919898 239784289840338566) (.w4 316909369678963501 136308228484566957 298998896429700614 312124376755410446)) (.seq (.w4 41452947763437621 305049547539940466 298997779890771066 312059506643113486) (.seq (.w4 128713742726532570 55242159333120970 251857369810144806 68899339452228398) (.w4 243273079023805142 61152201875065894 91560278224079006 190494145678615690))))) (.seq (.seq (.seq (.w4 198660089585407618 329157388067083390 232746814023604693 54676756952979329) (.w4 6833080494133086 190351286343108842 191901756744865062 124343577791793726)) (.seq (.w4 101831057034644298 105062212324100862 250726973086042966 338378348990369310) (.w4 6829747604095346 34697844721916374 138415446626081690 100840096263510842))) (.seq (.seq (.w4 136595776542415862 124910153949978930 130394625427800259 38914124155654094) (.w4 55242159499841374 335596227097987890 190354580730356874 191901756684178726)) (.seq (.w4 198373658216436854 6863768155235467 124908491640868825 84944559778989211) (.seq (.w4 206673622286271334 216669248159547890 104921706761361770 197527755754636826) (.w4 71708664541027114 190071791440434466 85398658148930890 0))))))))
def a15 : List (Nat × Nat) := [(2481,2832521344686401604571455649814017302459793422),(2318,23202754760108317772567578153603390762707899785227),(1709,10913001067137071310039784958853262),(562,130214864589453755122228047135341772975588517362122763),(1585,23203256529599371355819040383114392893128519819298),(2058,628941549561503370817036681280),(1939,2452289211060886854166567913926403169592043121297675395168),(364,23386869885351600310459982547950529243065669648442),(1941,39099584693280851934917725167593986652532662100124),(1703,10364942730034353157425118852702266),(2251,154147450912323232717086907),(2217,2274912875359208862029118055159232000636076064),(2167,318538525533626119515529511838015417499662),(1653,23112503751833549265054594999272080694540896043072),(2384,2843689415956958174565079328155978397767172154),(2338,190835578803594187190708554338494331066609387405049914),(48,9408924955615939649699),(606,1326527037303881734522013625815428943655562621015533857010058437175402552275564278875591492858189931271773894211065200651)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 198660089535727993 31033254102242430 40327047850557450 127165213492051982) (.w4 198514039293416566 126173749278512250 245663881048300254 197527777266833978)) (.seq (.w4 115055505983080182 54678397673475206 104921474805598930 104219316418448314) (.w4 102812280851465074 191760628414879042 191901791116531102 122234445164385962))) (.seq (.seq (.w4 51264578470742570 128142430471785106 316170064081131630 91560278498543146) (.w4 202738165395823086 122240552423990806 289571360533483306 136449219195768782)) (.seq (.w4 202736163936600946 122240552423990806 13027938286538538 141371049721267166) (.w4 136449219193409146 100840096263510842 31040791965146102 329114825144338342)))) (.seq (.seq (.seq (.w4 136589462806402366 184583278602814358 76216365006294494 81846252116450698) (.w4 254384069142318714 144890534934807474 61152605783917462 233559675413005866)) (.seq (.w4 184583278602813522 247913398998240734 271702167455731130 124348810250754986) (.w4 102115486814506554 188659803623066830 33707678618158182 492592073736246))) (.seq (.seq (.w4 35539323446823626 54959692386337782 61152201866944602 55524819756977078) (.w4 92402323920718738 329118419778603898 202878902879721966 204145913938515622)) (.seq (.w4 122234445145904246 32305311813668650 124910153949978930 135883043762644107) (.seq (.w4 493532546270330 230599463559564726 61152202045857322 294362960289402398) (.w4 190351230491234274 122236137362887974 198660089656448518 16646575022347390)))))) (.seq (.seq (.seq (.seq (.w4 188662848731940050 195133758151529730 298997779890771066 136483991287961102) (.w4 129412078400379381 140357597542682254 125890359859939458 70534105078626)) (.seq (.w4 233835416362754230 74242308818410242 124767672591779422 211748856510219794) (.w4 35678089588313630 248613832016199694 190494033969224174 204427049612285210))) (.seq (.seq (.w4 204286651426870918 298997779890639990 136483991287961102 190353227613146901) (.w4 17668311294774750 34128847405916306 220043142619798102 127441079311342070)) (.seq (.w4 9224767498552850 35678089588313630 6827870747951118 195138336681168678) (.seq (.w4 191901756744865062 198373220187706486 198660089501652490 232678619647775870) (.w4 232748351866210878 136480447775837973 129972219403772089 198660089592090214))))) (.seq (.seq (.seq (.w4 136129472820614270 127306054155043186 5425920348069878 2603757625606146) (.w4 80293196201264162 125751761393356282 191901378799673414 79734914823165446)) (.seq (.w4 100840096236512750 299000958042971126 143063468868572686 190072165101538826) (.w4 188630818154677210 37657729978933918 129412078476263506 198515856051475746))) (.seq (.seq (.w4 298998896429695894 37264061997454862 33288223603105781 226380091987001486) (.w4 202739479558298590 211741219878803674 190072169396639054 29775502037194018)) (.seq (.w4 298998896409518602 38917727485629966 136305599938732711 124910329894871718) (.seq (.w4 28219178731217575 312089527347515226 70534131555294 12456403740729526) (.w4 242422426254770190 32305440709477338 136447003128437798 124910153949978930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 190494381802065890 233559486370092366 342494210768280615 130115774389486638) (.w4 184301550065094246 32305311813670010 184583278602815398 25972738078510558)) (.seq (.w4 10907552909435402 44408434183471458 136167679950529150 184442287469175058) (.w4 2604629414450694 124910153949978930 138134993999004755 342485740953341718))) (.seq (.seq (.w4 267895911647084558 65803647297192130 233558227976654630 202878937240376614) (.w4 198373658274239822 124910153949978930 136273440314560010 123638834983017334)) (.seq (.w4 190351230656388650 131065968371635626 32305208770626010 184583278602813942) (.w4 220050649156521438 137012104709080274 188659872335205802 184442536657355898)))) (.seq (.seq (.seq (.w4 313781014436810551 195138336780000954 43005233857664642 265082901286558618) (.w4 4294595978140090 136308206723599802 115338050466028118 39623360412323638)) (.seq (.w4 352438605907066 35539181597949966 109432289978024950 61152876138138622) (.w4 104217804610145206 92402323973151598 143063460172860282 190493999649727626))) (.seq (.seq (.w4 184442102939457190 198373658216435282 184583278602819082 41588448880332254) (.w4 188658618267533366 141380322586199578 128150375975161694 102248922995559250)) (.seq (.w4 78746393683758622 80719957025298854 191480480522766910 198375118563120454) (.seq (.w4 198660089501652490 79870390921270398 294354151352245070 246789372845295598) (.w4 17068787677597482 138419634132549750 40322559871751410 495688731394102)))))) (.seq (.seq (.seq (.seq (.w4 105483836347713074 102816331164617642 184442102867757914 299002852247014802) (.w4 71428087295710734 141374009257401199 66781606948311062 60450520312518530)) (.seq (.w4 34696156982747862 123786152495356826 190071791443842338 191901791116531378) (.w4 184583278602819242 109425211876904414 294354151352245070 136589462934456302))) (.seq (.seq (.w4 41588448707057282 495688793784374 54958116194680918 105064759289250806) (.w4 102816330988200026 184442102867757914 298997779890771462 245942572856317454)) (.seq (.w4 202741334951660294 144899283879494119 104922492889010014 100840079112996386) (.seq (.w4 17107290876353478 211319724694638138 191479161967807038 202878937239196966) (.w4 299003024049771854 79872336597030414 122232688606643754 310825049134433242))))) (.seq (.seq (.seq (.w4 130394607974941290 316876212564594638 496294227936378 291400188750923314) (.w4 202738161037548450 198373220187706486 198660089535731210 310652861848425598)) (.seq (.w4 190351797481440482 66507694338051550 91558908363737770 66539499691379174) (.w4 88314803446681437 54680403370379962 211747185803070258 17109180771146742))) (.seq (.seq (.w4 190494145678613402 82263430796875398 143070083048213502 71433258316138138) (.w4 190351621380187274 101929649030633090 73821100188469802 310828254456909306)) (.seq (.w4 68896839736300834 124910153949978930 138419299117109198 188661714976702962) (.seq (.w4 35676968349926522 184442102867763290 198660089656448518 130358634502624382) (.w4 244957822715372158 228166094 0 0))))))))
def a16 : List (Nat × Nat) := [(1653,2843689415956653930990965358920944760293949504),(969,6014350222536304975883),(968,3028546458692517622531212206946445467025724089877946138769),(2338,347125402934847943801784055419998300643392),(1016,190836674929822185367897207098794322274933899124015162),(472,13584146749347139840914816117152497531436669453772728462675643126309322816),(121,190836675097106358574929481858854750369408815911665722),(724,42373706450085019488501831603145908282),(124,11706221247907376060506707359400190586157695546576326189647049529122988090),(1740,27520346645666849285096486855619730588451172319671509976563746)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119841641435568945 251857369810144806 6832483485942258 195138336681165286) (.w4 204286651438534110 74668365248143790 71433258316139518 143099009664885898)) (.seq (.w4 290134311776620493 188659764974918718 40322559612618110 128000760691884990) (.w4 291400583887913970 127159432540261682 253682529221674522 128851971754363742))) (.seq (.seq (.w4 190494145678610402 128991536803944066 299002852247014802 124486120405669390) (.w4 143099009857554414 130400870061382229 188659803776556394 34411546447908814)) (.seq (.w4 128704448133669350 291400072786805746 144893124859987762 54679621884123010) (.w4 273526514909382170 124630744763801602 195138336765448162 202879328081220902)))) (.seq (.seq (.seq (.w4 184442102928053926 299002852247014994 61154250645771790 294354151352245070) (.w4 136589462934456302 3026853639067266 16681638077595766 190356028134327506)) (.seq (.w4 298997333059376554 252310944204396046 288726236644710797 90568093727264038) (.w4 41593685447609934 118855774592763002 35678630534774798 248903140984032182))) (.seq (.seq (.w4 190071787085564762 184442102938144222 59463455178298886 71433258316139518) (.w4 230993102795640210 141201936540961014 184436605484998842 124910153949978930)) (.seq (.w4 4301488423928794 125899310631685978 34698841337305486 127300183067794330) (.seq (.w4 246790884830683126 190493999649721790 202738208352703770 198660089656317046) (.w4 61154237705294974 71433258316138138 143063825292797066 45113114609359875)))))) (.seq (.seq (.seq (.seq (.w4 128142541896090074 211319724851400186 195136365404686910 32303190093534530) (.w4 71433258316138718 198660089488018834 32694368136533118 190351698697846858)) (.seq (.w4 124910153949978930 138274661796449935 68895001542332018 198660089653304682) (.w4 55522754098041982 190351183246205102 1903093743425154 353499473446046))) (.seq (.seq (.w4 493811893076978 184299621775639542 184442536657360390 248616641087309319) (.w4 267897651022204530 129973417773049314 32725234879235950 128008508933341302)) (.seq (.w4 115335533606276390 188660258970208782 1900984775017546 67627779911912138) (.w4 55802429165602522 105483836329625114 102253381211196330 191338570568502814)))) (.seq (.seq (.seq (.w4 184301928080414022 198516281201726586 124910153949978930 294354151332056530) (.w4 328799137326237678 188659644802205086 4161271438057658 198516281253368950)) (.seq (.w4 184583278602814358 3738538467102174 34701306508283494 263814808007937594) (.w4 191477190546627950 198660089660380486 54679462837425278 190353266417538946))) (.seq (.seq (.w4 267163934330263174 299000764841133246 34695602834970126 17241250999603163) (.w4 311985460346298674 305058025850474353 190348511842993378 198660089535731114)) (.seq (.w4 321483966210053246 129975041209074510 190356968533071018 184583278602815398) (.seq (.w4 3032523153051102 138278540147885258 125899198962536306 220052475583734554) (.w4 294776771879705498 102389471506533926 287880201034206754 341641432148287558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 190071933173308418 184301928080414342 198660089501652486 190497448407274622) (.w4 108017837010786798 329116796488975914 143099207246744978 43453758279582657)) (.seq (.w4 6835356961414753 188659803624119194 352893877945446 35678037892464654) (.w4 127158298832865198 267615299848181634 54959692248057362 105063754233613222))) (.seq (.seq (.w4 124626200860625474 32309297425092578 198375548073222450 190071791439387118) (.w4 202738208352701918 128991536803943550 61965734205787538 123921297754754502)) (.seq (.w4 190494776830529270 256177717175194906 198800589679460854 35263668193919478) (.w4 9922312904179754 97181200715287206 8093275363281618 248898665628502970)))) (.seq (.seq (.seq (.w4 272964127534288414 229617733025336762 271696536867899638 190351630175771094) (.w4 202879328020534566 138983894182467242 61154216298878594 71855470781204074)) (.seq (.w4 288698277532339602 144751618539461030 202738152506464750 71855470781204122) (.w4 114212986893995410 19773640783897678 14288782927004174 22029795866774346))) (.seq (.seq (.w4 251149816887707486 80719957055834302 191619933815900734 204286694376543646) (.w4 202736872455347046 8805951066443294 16397762360315318 297458910382195534)) (.seq (.w4 115053569123360782 55805521645996746 248897454447724058 190351333598759786) (.seq (.w4 204005227927377178 61154216243565694 55523217691707614 148127523015303342) (.w4 71855062845299530 324297466214161254 19069931838839486 81561143467123058)))))) (.seq (.seq (.seq (.seq (.w4 29766479365211830 247495684675282230 147845034407303590 190354580636770098) (.w4 204005227927377178 123782862460490878 245941039436465866 71855470781205254)) (.seq (.w4 246790687180262802 289714173663061558 107420919462563926 118859833445386518) (.w4 287880209884449998 102394264554904882 99294230284798478 59464885538069350))) (.seq (.seq (.w4 71855470781204170 190071791439387118 136594573752866434 298972114357260374) (.w4 326441676063450474 211321850745915626 202736163876445550 35222587637044350)) (.seq (.w4 219066793359902166 21190834186294802 247494516493327178 59464928485378822) (.seq (.w4 116182475328522462 144751300971403934 124910321445968366 122234445145773182) (.w4 130960409782452314 102812615935332206 322922276831398663 70736000655594))))) (.seq (.seq (.seq (.w4 8093275320680746 184581027879914246 130956630202061942 202736528866873198) (.w4 14294838857337607 21884707396718698 143489078702443698 119704898444272410)) (.seq (.w4 95211627521968778 91552414320365070 191619929582145554 204145965480744266) (.w4 55525459723097774 114493359197719350 190494046874043922 134761945642505506))) (.seq (.seq (.w4 66219683551971318 87792694299526690 11475725290117453 298996903838687466) (.w4 70735998163498 8093275320680746 55241485170969022 304915402920103462)) (.seq (.w4 148127364080147446 124910334330870254 3170323838735486 138982266345423218) (.seq (.w4 8094412496410242 144723565137169930 308151393550441274 245807148086263910) (.w4 125892133916705766 92261513384628330 61312502 0))))))))
def a17 : List (Nat × Nat) := [(1641,23295381041420643233243337003569396871119474786368),(308,6774834873071945928998489248317454),(1409,42373706412945305639677056621541433408),(125,658625812788549052335552315403),(2445,4564047301112006540387323203878976),(705,1563334041025103342538798626981763677371570806099326640200),(2384,23295503695519401366037129856253775034508674064413),(1742,1094416073084256944554796236858),(467,53466118456432662562741280860973686514843205120387373711374588230233282618406911426527236)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3172226453931853 8098592602784114 326443020437718863 188946745264018558) (.w4 321946408630819986 21181492643963186 248620948878852898 247495950713954778)) (.seq (.w4 341647736970610510 55241897360688790 99300539618757426 190351629859225970) (.w4 124910368691524890 138982206260188286 78147521771277962 55242159333379574))) (.seq (.seq (.w4 54683229501328058 197526630656843766 144751227720502098 303365503926212010) (.w4 79870893533631782 59472014963837218 122232688606643754 82302046857925922)) (.seq (.w4 19632920428347449 16828603416777882 141098456742428774 42713928947794726) (.w4 211321850857588978 125751761443429706 184583402994734370 198798422049595763)))) (.seq (.seq (.seq (.w4 190357681538932822 297454310365269470 2083430680958078 197564091147033569) (.w4 8796172495168433 220192692422542158 197532751021938194 2048280845815354)) (.seq (.w4 301256146801591118 248897467286358730 124910476064787998 79874153367934078) (.w4 294354151360366666 304176493620170866 2049582061265514 195138336587712714))) (.seq (.seq (.w4 184586293563166174 291222532994700782 251849836370010722 220052475583732554) (.w4 29772006819044250 96625479363928326 211747185585884710 195137048134359970)) (.seq (.w4 184583072354864606 303363652746415698 74663675183961382 55522754098039806) (.seq (.w4 198372520002789550 147145212611071378 190072165101545014 263815700132504582) (.w4 202423289436380526 242006016370220294 96197421303537150 66924457508935470)))))) (.seq (.seq (.seq (.seq (.w4 2048280890383854 118435013935307682 112804809975990006 61715452479868210) (.w4 97464591296438338 105632270417462834 102394264554900406 82264994193803790)) (.seq (.w4 55522702309788670 99294096999784622 233558103526411914 191338415949813026) (.w4 191901756758234438 136589462748075650 324474770061334022 245137000163217263))) (.seq (.seq (.w4 8373925826986021 19079054330242410 3448569027174710 84234313876446026) (.w4 120545333301807026 147854307186648374 202876901429417250 124626982448076418)) (.seq (.w4 249183275951524418 266066547674621239 335168826267606834 74670495460561010) (.w4 121671001189977126 62700700791670322 54682976102714066 54965469065317286)))) (.seq (.seq (.seq (.w4 204002144121588650 136873398799636138 271697494583481986 55522702355531466) (.w4 190497031792958898 136589973795183086 303404742746378326 303363176002555233)) (.seq (.w4 57774605219204690 233562024562723878 105484450590165706 104219312076167042) (.w4 204003230717381498 147145212611071378 190353266417538730 303404742746117766))) (.seq (.seq (.w4 236236161643125469 96195896588311006 313777904711174822 64818188354258866) (.w4 124489839924677466 194716270343823790 124626982466426498 55524278756379202)) (.seq (.w4 67626246715415986 97182441953627246 55806127239269510 97462624159599542) (.seq (.w4 104921466360892346 138980436658162578 136594573752866470 190494046866968662) (.w4 324476079945487650 22176438993591211 184581027990414282 76606663443021914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 336999749335976078 191338424500034306 303399361102550342 248051303113622253) (.w4 20618740001349754 126030921203646466 81278672155516746 237919651174485930)) (.seq (.w4 124347500276681050 298721347085207466 303359864686320866 190071821464830762) (.w4 204425013798180158 128991541117523590 126456513876266454 223849162257010314))) (.seq (.seq (.w4 13310079236805922 637624527814826 113083171263030758 83528212820197910) (.w4 22175983558926642 107453933540287830 250443432338463562 194716154325962858)) (.seq (.w4 184583450313428446 111958555431739230 130960409773280562 120686074999279182) (.w4 245101940492930254 97462860375594626 90989752001694650 74664534057747994)))) (.seq (.seq (.seq (.w4 55523307884447386 211745605204516274 190494046774560274 92399961647551778) (.w4 104219329257082242 136589462817933282 103377915349241942 136911233107955566)) (.seq (.w4 62145430246071229 96204490836216322 69035524130409126 120686573126753506) (.w4 194719573049019746 282533327635418706 74663052249991326 233562024562723838))) (.seq (.seq (.w4 97182652440577754 105484450590166150 105626459333920722 190491392437983106) (.w4 54965469065319714 71005217625803690 204143895239005862 289712610352500590)) (.seq (.w4 324476470777288322 216106928538753962 124202751396488282 232992958802626258) (.seq (.w4 322360082534434682 245806250462217190 265087110348607594 273668566624438194) (.w4 124490475425826610 245101940332366362 97182746910726018 54678397632187502)))))) (.seq (.seq (.seq (.seq (.w4 57774416206564050 105063754233613222 92402323787679274 138982073010555770) (.w4 136594573752866310 204145961141474430 202879315198023298 190071791439387118)) (.seq (.w4 147186130611017118 125751409094236197 94374422569586475 140810346101939130) (.w4 122940520554372014 191760675660305730 192606839940909846 249359421168225126))) (.seq (.seq (.w4 104366784104176429 101546266344627118 88034509523979230 55804091359889618) (.w4 97742187861181986 327714064282094306 192603133412841086 124910463181198662)) (.seq (.w4 146304395320036118 106929715793430522 88175607966276553 136588161304037206) (.seq (.w4 291228657569303074 190357234808463974 184442102865663402 227335684682096902) (.w4 65938199905377630 191619903815750946 243267090664887626 227363081104722930))))) (.seq (.seq (.seq (.w4 309837903581743362 144470294056606586 191339743148844078 146304395320038726) (.w4 138701276709460698 325598861745103919 55242150779489174 202598870925903378)) (.seq (.w4 191760675661482854 128284413309687198 240140949190806954 117030160296511938) (.w4 54959657859090890 249326233917393830 190493999649722378 146304395320038814))) (.seq (.seq (.w4 217341476115646458 236096024279617014 309874397852008942 26535066319266929) (.w4 40327834085038590 297455336691270226 54678938937531258 191479230688598630)) (.seq (.w4 184301373967242566 146304395320038522 234152913344466494 44262311632118657) (.seq (.w4 293377119214573134 184301330903925226 321972435973510266 319551672159642221) (.w4 297458506647934466 55523376752565114 234159141227531186 0))))))))
def a18 : List (Nat × Nat) := [(2166,1250646576211154762175533402201787635605866712219986829326),(1403,128153553204397947262197777),(1789,15895369212579305611243451367559918885953480015883),(1768,5486593147380524080955793425778952104779710621),(1741,10993697419284594610420666553974842),(2394,2274910151604121163702107866994180515631964177),(1045,68009604530191168281575488),(970,129967163429916696200372369),(759,179609876004205619296281554635166843737950415655338042),(1615,89395735072569847832614246702495531066),(2315,190088386258792936280788987092815499773986562063990856),(1771,190088386269943308880054298663583358910310741608824890),(1544,129968417871557505827782801),(2201,49267933412311246267867179),(2287,12606867874480865214906932149573591124876640501771),(1663,43327943123426027314378256714455984291827643198748818123599780050565238905448521553887087660962415316298001660076738977353383940)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 28500258375014909 81846458130957662 190351685994352042 194716162914981186) (.w4 147007687660342750 254809691673792590 257594734199771198 106894290895181834)) (.seq (.w4 147006257446064138 146304395320036118 92115149489085359 301678413947313018) (.w4 146304395299986330 97462477272354898 320250871417739438 233558270752135486))) (.seq (.seq (.w4 103236889973298466 69739890335879234 255653472494454383 101550213427305026) (.w4 54961199760475714 97743871489411794 202594601728543462 54678642559358306)) (.seq (.w4 323633527508375778 99859190171504042 277289757755508346 76212706686340678) (.w4 225955959759375010 106610402026785482 54959683619325670 105345229197477410)))) (.seq (.seq (.seq (.w4 124062207215209386 216813013806031758 60307781257070146 123077431391624170) (.w4 109007633905552958 79449329483713322 54678419105449918 124626196505888378)) (.seq (.w4 123781668354729006 190071791439387118 203299732369642910 146860726829781058) (.w4 324474769927772890 218784803167446063 211477776893198 299005691043053670))) (.seq (.seq (.w4 42723789925189106 3167751153325182 80856089301582194 251466544957164558) (.w4 9785625575755501 104360711021332470 191760675785349930 125610554492162058)) (.seq (.w4 291222816410506558 245798670105518642 297449079039792418 125610554783405182) (.seq (.w4 244816046012697214 70688728353218 247495950714610698 57635212178037738) (.w4 55241828633217486 127159454096362206 191338458899354978 184301374032254278)))))) (.seq (.seq (.seq (.seq (.w4 99712907787174966 301675279612710978 254812603690323814 324650610163912766) (.w4 88175607966276553 251429951801984854 191619933880519202 239609269956018455)) (.seq (.w4 322503787907451142 324611315622282082 146582563253063690 146863557105099134) (.w4 146304395408904274 328560554063138270 304486473150702710 124908753617752134))) (.seq (.seq (.w4 37933239376745598 146300607025451086 88320239806421722 336998903099491874) (.w4 194716192920770174 304525149349026890 299005832816695741 245808308011996350)) (.seq (.w4 35115307039133150 107601233909425271 227363081104721502 91418291154389474) (.seq (.w4 248614407729123338 254809034628078062 146864055417376830 97886430089880955) (.w4 192609189409791394 85924532985236006 124070384637247514 205132850064068334))))) (.seq (.seq (.seq (.w4 95919730209787398 124629250195920166 99716425428568950 292638712465919402) (.w4 14293980010845334 81702409387451282 21182308693255534 107737805172181706)) (.seq (.w4 55522642339631078 89019173772396058 105063749938515470 325605952719887018) (.w4 91416671876358442 195138336765448202 191760675659519298 146860726764375518))) (.seq (.seq (.w4 123078848654671962 88033723540244206 99719333106224378 146440507113940346) (.w4 71008005098773578 147145474637762630 113652738769003526 128285147758659330)) (.seq (.w4 70950974686979 125892163875969866 247496328671201026 69316986334807686) (.seq (.w4 184440908864757418 192603056245116994 140774600274546206 282256212071095106) (.w4 20900747576547278 27374285446643734 89865256465269498 126456445146433134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19035590471648606 21189592867997142 298724774430448458 91834022341974906) (.w4 265931277524340242 110973792437868762 77478944478268334 97743871489410586)) (.seq (.w4 127162503425624802 184581027938768226 123078921479197818 99719333106223038) (.w4 146304395320036214 28503771716851102 147150946347847758 86204333920127055))) (.seq (.seq (.w4 95915959369008870 124064011024930086 213148530302159931 81283400700862282) (.w4 247487786055962106 69316986334807686 184440908864751534 124630822113318546)) (.seq (.w4 198940894609050003 17390535453638902 184301373967237610 52566032811136122) (.w4 245798670067636138 247495989356987154 126736910815924218 111115212939921810)))) (.seq (.seq (.seq (.w4 77337004414929882 105484424758756914 320255067600260018 126454108635072590) (.w4 62419088342721574 99716266656859666 146581244546721146 37938698230235226)) (.seq (.w4 194716128555110478 184442111474470366 241861838594445378 325917329349349458) (.w4 203301179687642097 86770985979121735 74667076758867874 46098701419908058))) (.seq (.seq (.w4 21044732013250038 14572817792312586 194997732320281190 7500807258309854) (.w4 127445894100878806 6685221872928042 146723201979580782 86346209405374190)) (.seq (.w4 140818158811154850 216528858801969094 91272652887628666 85079739566853650) (.seq (.w4 118574265308483078 289007191929719458 145174531203603354 128849656854418558) (.w4 74663597837194610 240031125826505486 118861585800956670 203302180499426558)))))) (.seq (.seq (.seq (.seq (.w4 190492655344750658 109465709248320926 190073938814245985 291262299099929847) (.w4 95774586117104574 58344452933229814 60307845678962374 81846402407536814)) (.seq (.w4 287600396993629162 106752350697491654 118854524812462302 55522642164255998) (.w4 105063749938513434 146584972810458486 233557639442401274 190494033973679394))) (.seq (.seq (.w4 184581027942831430 146304395320039058 325881397487672026 109468483752497182) (.w4 22170477384762989 57632154161319418 72054523889818 127162503610567390)) (.seq (.w4 184301683265836386 7952065409253466 241867336193736806 138700606693905534) (.seq (.w4 239469244454112898 321943642715228203 146441168594470954 216562234844978250) (.w4 119418299433421141 333481097301265014 91272670233175598 246643112127699834))))) (.seq (.seq (.seq (.w4 5418713281396886 126743078303236130 239607242628601866 184301593072440746) (.w4 3170336671993938 3589048630838246 184584597183340850 193306928262352350)) (.seq (.w4 203305371690014074 233558326781481026 90427669707953446 30471270700980235) (.w4 80290889808543898 254810851423620602 13019289270161490 241867336193736806))) (.seq (.seq (.w4 138700606693905534 52574498377272962 338403443395723418 3595413989163638) (.w4 13028180127973602 184301373967241062 35121384248908874 291227656781893694)) (.seq (.w4 43840640619716474 247491282334974570 96900456040439226 192605435510851106) (.seq (.w4 184581027942831394 296156750243896394 70375235459646 53698526592697614) (.w4 283525851790250058 236405134078318490 0 0))))))))
def a19 : List (Nat × Nat) := [(1771,13639407906610048593862121008332981025321918141155335800023975539600064570),(1501,8721914023694976306095024151003182),(2143,18635907807723910022070534530848099904428219539473),(1786,1064701279203880161880942395558),(411,15791259700593956249740),(2395,61675488570056489841337836834568085430415767703936928356364325423372625363339573131878412),(782,204067073659540336715660038263834382579056174350999239581362217024),(2315,5152356029116928446870336035160128),(1041,2854839789054805716153129865093012496265134176),(2398,91389292983752195874075028978187960360),(1853,1208347961669936946350080155785),(777,5152289174006175546388016297214016),(2344,2821342388866917421828472091957847703373619272),(522,89395004777062635144227195476022722618),(1538,190088477435361096089664293393071647646545836556157000),(2302,1551053872351478653909772743851774410860786071445042339857),(1679,1271105659952546705899381068792390044674830538120270911516986965525395793669877116059034548316353625779619398257639276548)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247494503560452669 226383321768332854 97182678232796398 77337004454382554) (.w4 54959683619327562 105063749938521350 320254049775195514 233556621743954182)) (.seq (.w4 194716128559568162 203300934895211942 147007687725748290 146304206237797790) (.w4 346997203857672162 19069931856790678 16828603153716378 88320945252795170))) (.seq (.seq (.w4 127162503425623586 184442420758648162 298997470508286042 184584992245228886) (.w4 105035614699589694 225400861068299574 216526792947475798 190494145678613402)) (.seq (.w4 254809691770131870 122657207420260414 347836066705018498 54964171906026574) (.w4 243125696980519646 90427111256562998 191619929581096434 99716425476674974)))) (.seq (.seq (.seq (.w4 299006563213417215 21184786809168774 247489538418090282 89305609428343594) (.w4 191619933876064266 146442989599659338 244711188509957194 77423347181105)) (.seq (.w4 321937518167530362 8102410985209958 79730482348628778 71708737592034850) (.w4 192603133453735550 124910463180018978 122658349827953790 245801066516381786))) (.seq (.seq (.w4 146304395320040190 244714688908296562 66078941789231401 251430308307207706) (.w4 319686555865752679 308013117931061718 30470063516357758 190355005978772058)) (.seq (.w4 144441248206228958 190494033969226854 5252228711781702 185853863026432342) (.seq (.w4 10485524859917486 293930246578700442 328560791226876382 319686121782182690) (.w4 138697192286528050 184442102921235934 245805404435578970 146304395320040190)))))) (.seq (.seq (.seq (.seq (.w4 63580099667467051 284782473092209773 68329989786640182 333628840026116170) (.w4 109712425004112126 226665355122904114 89300726209387498 191619890927439882)) (.seq (.w4 184581027943093578 122657207384347770 103233990814662746 145172886286831682) (.w4 286371508043453822 108581439779571897 52566032896200182 29907216891713450))) (.seq (.seq (.w4 108586525244326490 287600963993535266 97182746905090726 112523189021115966) (.w4 97463135277091578 54678191462483506 105063749938514874 323775145597015414)) (.seq (.w4 244675273930379334 216527669045435210 122656060560441434 195139655239803950) (.w4 194716162914981186 184442111474470366 146304395320039058 325917329349352154)))) (.seq (.seq (.seq (.w4 291403096597406505 27514198312551418 143913159545267010 92256230511418234) (.w4 144476852323159570 125617839896862006 184583063754183970 146304395320038518)) (.seq (.w4 97884609016044250 202594597393468230 126736768167548318 16546518575026186) (.w4 21330858717282530 3458670821974278 193873919879747758 104219295071933826))) (.seq (.seq (.w4 55241223066553338 192603133505899230 124910372986754338 122240385139151998) (.w4 223563168929227774 103096152400529402 248617238035501122 125751761399092615)) (.seq (.w4 86767283873946935 95918858454115358 203301102394871142 97182450544086610) (.seq (.w4 114041680064874034 59606250011037014 140810114173835010 20022165975799106) (.w4 344318175829099082 146726216856838746 21603649189648382 93665190173412842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 297449590303164982 8096174659279738 144475095669214734 125617839896860962) (.w4 191619929585554722 128993289150862758 146863999589090494 146443560923895162)) (.seq (.w4 190495318123420746 97180990275523998 107741971285214770 241969836481381914) (.w4 241724438139177354 60308940971516506 203301102464337578 326829473915670098))) (.seq (.seq (.w4 19778094618052014 140814344945997822 128706273570392710 91552448680103910) (.w4 194997732338113210 146860451849771930 321665393306933947 240731720820130258)) (.seq (.w4 347418042982138462 226383751386955874 106612150028536522 54959692209522758) (.w4 193446884035724834 240035807495002358 138702711301545758 190494145638373870)))) (.seq (.seq (.seq (.w4 323632058725240286 79448324670688658 100559969916357062 223563168956091518) (.w4 103096152400529402 37936529286439982 145178306338036442 324474769927770190)) (.seq (.w4 105064166543103367 69741303391131262 99855440777119250 14294837894155122) (.w4 307169376026693706 255512670484109210 28922204600867066 97188867402438830))) (.seq (.seq (.w4 55805667677505122 105484433348167210 226522891038297010 225399641273212474) (.w4 58343241854688666 42719744261032514 190493999649725338 123784825270375706)) (.seq (.w4 69737437786088430 223563168940886226 194713362554095610 254809691884292978) (.seq (.w4 146304000183436342 241968844548280406 120545346091420818 285489180090373506) (.w4 97884609023773778 122234445153506942 71853310411869310 63370441906918814)))))) (.seq (.seq (.seq (.seq (.w4 76211181986057674 242006707709610658 264243763425778882 97188416490251018) (.w4 56085841272573014 54959683619325562 105345229351880226 309417276144159658)) (.seq (.w4 280286033371143738 81842154559314182 233558343759369606 203301102460016042) (.w4 323629632016947930 98869990689541522 116885917999106826 145172912027534866))) (.seq (.seq (.w4 325880800531647254 324474744259022914 323212765772877910 6685690275501590) (.w4 59604265810592110 8100267652095170 119981515699069190 95773628435337226)) (.seq (.w4 315606293996047018 190071787051361762 241863002465177054 98875410728945390) (.w4 223563168940891438 323772495574013310 105343704494577298 97182441953626262)))) (.seq (.seq (.seq (.w4 97462675731842610 193870363678935994 99855440746321310 122234973492416578) (.w4 145178306515772462 262872346059804518 16405733842166065 297449332334068558)) (.seq (.w4 347420233368932362 245804807413497954 195138336677109038 323633235546279390) (.w4 103096414602073466 54961616402974306 193870363678935978 99855440746321310))) (.seq (.seq (.w4 122234973492416578 145178306515772462 226489825363169366 276767853715596146) (.w4 190355473938056826 223563168912181074 103096414602073466 105062212352674806)) (.seq (.w4 280281927189596874 190494132756746310 254809691673790458 145180664349134910) (.seq (.w4 262869571676082262 496878342183845 317581527695564614 144471423513330130) (.w4 91975812072935398 95779770126109226 58343649774340774 55936682))))))))
def a20 : List (Nat × Nat) := [(1727,42041723984548031649913658446777180316),(2329,1551065844881581257922191938643552265491006919614959534138),(451,67795009280730383623840863683244261400),(771,1064701279203880155283537051807),(2315,628941549561300708833805008960),(1869,129968934380401465702604963),(2125,209827042847736089148754775211527804390919211521426611606536724544),(525,7650162972267547428961147529513573528383310072455191549991624247895115488588565381160),(428,63416393185355766586366346026378787317184820300890732588120388554833463902899333976129600),(1377,5111724354798872205540121794641984),(1867,4868335439555052160452754779209792),(426,213712617638187357308887673574904319636000997676211508612735573866164482582009671179074268701810654491255730517735559625416296458513648833778185129437560844)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247490779548812969 245804807580884122 243127316313612646 111115212976228630) (.w4 57493821698542554 105484424758756914 193590318763150258 146587974955375270)) (.seq (.w4 98871120068810118 223571393760528594 123781668354728942 190494033969224174) (.w4 194716167210997054 103094146783057554 122234973492416578 324474769926726702))) (.seq (.seq (.w4 76352438998705135 57635293782416130 97886756460890266 192603133505906026) (.w4 194716162915767586 130682138975476810 74073388851466318 146720500286031934)) (.seq (.w4 274516500528564434 125890347091696506 5002857478033314 31878430539324258) (.w4 291537713575690586 326449728905609318 191338458851246450 146442981065297374)))) (.seq (.seq (.seq (.w4 42714985212484682 291576879513535462 125610538448652417 298997298989140091) (.w4 298722820458611510 243272211358353530 57494551865006298 105343687270402198)) (.seq (.w4 291539874237320106 190355040100099434 194716162915767590 254809691752697310) (.w4 146860726714174866 10460044019571418 8092712946697686 255333309426631026))) (.seq (.seq (.w4 124625212835700598 144476147891372330 105209302284442490 55241592409754990) (.w4 202598870925903378 184583158244642334 3170323763106934 99716425587688502)) (.seq (.w4 237815635804229698 59047440252210529 57921338478759354 121674390052216118) (.seq (.w4 117025659016776462 55804774270962430 105345229163136554 237782865166666666) (.w4 195138336765446406 203301244193543462 130678488213032530 146440661703921742)))))) (.seq (.seq (.seq (.seq (.w4 255335706025466954 124625212835700598 121395831269294378 55248580345530310) (.w4 202594082037373818 194716192920771174 122233654871790718 99719891436372058)) (.seq (.w4 237815635804229698 19351883538039241 14576107551130318 112246056279674854) (.w4 140811755007315094 255235567883455994 309561548325456958 117026479403634050))) (.seq (.seq (.w4 55522642188766198 105063749938513434 225396995508738014 245798906068540006) (.w4 128285263721073122 195139655239673194 194716167210734886 146440502817396370)) (.seq (.w4 130674854688529482 120516760002433086 92404054698956474 190491710521935842) (.w4 146440502817396126 336999646182186058 239609269818270883 92255873997146302)))) (.seq (.seq (.seq (.w4 125614056133430774 239468532481558719 304912177413294634 190350212590410618) (.w4 128852946763978142 241867336193736806 138700606693905534 52574498459586178)) (.seq (.w4 338403443395723418 3598111228625526 13028180127973602 184301373967241062) (.w4 35121384248908874 261676138596732990 248474151153764698 90431277388732710))) (.seq (.seq (.w4 124629250196313378 185569045486602818 126597779879166190 42995807609365362) (.w4 299004235270654958 244538938995580794 79871490421622518 66078941680176434)) (.seq (.w4 54959683619326674 105063749938514874 71011956596089742 225396986918806590) (.seq (.w4 190495318218712226 203300934895211934 122238284811275122 241861838478835802) (.w4 145180664536704362 118546220494032982 120548876574067310 121389182754692606))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55241141475150766 202593802864495322 128991785847820358 99716442656148338) (.w4 256955384328297606 248017107461938485 112238149244879434 266493076592722462)) (.seq (.w4 259172382030761958 110129655252060846 226517848664115122 265504950665547786) (.w4 21184795257145922 123640351209365222 70441026553322650 111115212836507010))) (.seq (.seq (.w4 79870339358067674 97462727251266302 105625162247112242 241297630076406710) (.w4 256923163563070842 99719930156620618 130674854888547490 128989054255047662)) (.seq (.w4 190354580724065326 191760667069191462 146443560849184158 147150946258852938) (.w4 143203033863461595 101405838091953230 101549607695882826 50316862679484754)))) (.seq (.seq (.seq (.w4 72054570812954 48346314491103962 102671259971560546 191760667071548958) (.w4 241437341085799838 254809691673794194 146304206341866686 77620120062823391)) (.seq (.w4 57212265136725842 265608571993524742 136592370631772786 190493999549319414) (.w4 291265649165896307 195138336824959894 94057609627110878 65937937854695298))) (.seq (.seq (.w4 223564693611547562 193165250271840238 190495318176504070 89159871504160158) (.w4 50323626362244618 325035975988285414 48344244251991422 190493999566759186)) (.seq (.w4 42718314046492126 87583878393565262 326866675816401442 66078941688831326) (.seq (.w4 78604316101642114 122938673669412546 80718801643050410 138706576792684158) (.w4 203302180372683594 71430217604995566 147004788563711302 58516075639541826)))))) (.seq (.seq (.seq (.seq (.w4 146725482454518953 333909666269961598 112804608179771430 55804477926213854) (.w4 105345229163136554 80714734428949418 190351685989374842 193166684702971302)) (.seq (.w4 225392833734186362 190495318123550354 191338463083566494 249291059247389770) (.w4 99434362172020934 58337357592070906 245807805296744674 146862831336359514))) (.seq (.seq (.w4 191619929581230574 146443560830309790 248614953011846218 54966807943942226) (.w4 320255033240520282 233557124067561542 191619929581229482 99855427873346974)) (.seq (.w4 106929771633774658 114183070365195573 16545606773739078 70375392092466) (.seq (.w4 53839264081052942 128145131828613194 212587770819978918 300554323188060066) (.w4 191619899422089750 124910471773885770 71429904066614398 254809691676805910))))) (.seq (.seq (.seq (.w4 43001206305000850 123501576522105438 206673003816460823 120542232273814046) (.w4 264235542799122898 128991863335751690 192602983129746290 248613424004007110)) (.seq (.w4 123504922299011102 248024009570984198 19072186677527114 265642582736177766) (.w4 333904082753487314 307021624809033738 138703415581286662 124487941477307682))) (.seq (.seq (.w4 99859452293220334 193588145548233586 43001206305002850 248620325899538510) (.w4 21364690125131806 242005908857625377 212586911972132702 299141214509664602)) (.seq (.w4 248480383157738838 21325532765423226 193451003103486870 266771188564432242) (.seq (.w4 106752350699591294 97745473570932810 112523188982450050 79448998770707210) (.w4 55804319012292542 62453929103656490 0 0))))))))
def a21 : List (Nat × Nat) := [(542,129363770431257959850082444),(559,42373341329570022980582161912251515024),(1732,115353636605336146893577195723642114636102152362688545966456493060838999162944),(574,129968934533531550755446947),(1718,68009604327529185049903168),(406,527420793789707554575556518033),(2192,1094414559713301076531616235677),(759,2832521348674308728144217325729763928774017096),(2277,129968934380401465635397777),(811,152334099125940578825339096),(443,93934257293687707761056612681208378871417974234753167801227807238675412084496209313547408427555981735145639419128665486354088000)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105063749898406837 122240402324920530 233557124073458546 194997732380579242) (.w4 241864741890230254 254809691673794194 106929797468459070 104359834872253357)) (.seq (.w4 104397909745931902 325317279281907465 106507017864678570 241578482395191309) (.w4 93383174061103430 191760628414879042 106751251196089766 128572157858909714))) (.seq (.seq (.w4 124061992423725778 93383126781987378 212164686502758238 204993491446471926) (.w4 190069334758463174 81842764456596902 225396991213507966 106751251133176302)) (.seq (.w4 112803951013071958 105484450556480710 97462624159598374 55523376752561082) (.w4 99856433004612530 190490370374179534 191479200620025246 332635710415866239)))) (.seq (.seq (.seq (.w4 309554869760236270 57215696925690238 191338463234562310 117026509455951746) (.w4 97182441953627442 104366620911797810 71430479645444886 85536964678194470)) (.seq (.w4 309560582036333841 85507204764474898 107736413602777802 55522642172250926) (.w4 105063749938513434 104363726303856218 233556909304516010 191338428839040290))) (.seq (.seq (.w4 145172899115767110 146443560939231950 147150946258852938 107741971258444567) (.w4 217512217108351126 191619929520802026 13159106632977910 3598862837556138)) (.seq (.w4 3317168619594034 321269573309240446 45389311020964353 213288593763017358) (.seq (.w4 124912073635595486 236061451777672166 233977665712489678 326301286509782082) (.w4 91694882581448030 311243384419846690 195142330999441926 146442981065297374)))))) (.seq (.seq (.seq (.seq (.w4 248616761193077834 79561669766221906 184020993149078022 188659820763618058) (.w4 329545202278406598 3317168619594034 184581027943226186 243582711526265978)) (.seq (.w4 49892970799891257 281969097692873554 48203734370549766 213297496972395790) (.w4 35119631919547614 92117007966635198 125610963605855098 146728635002460938))) (.seq (.seq (.w4 129130388744507470 146304395320036830 130682138905742802 147004737077447446) (.w4 144439281076347910 126596091654898142 247770025512305175 28643014623824574)) (.seq (.w4 15414858833398182 7213267786072090 124201707513651422 184014676425900570) (.seq (.w4 15410903156064358 80576509414412362 6544531596711410 274227006798365222) (.w4 186835134010033278 223285782798734922 274376110924432638 22175279380896270))))) (.seq (.seq (.seq (.w4 141659783193109450 184581027943222774 254809691752567926 42717815625682386) (.w4 248617255027937342 64679000517873694 54962398115859982 105061447766181258)) (.seq (.w4 220879693219226 127157791790268418 213297496972395790 329544381704242398) (.w4 191619903815752174 71429904011302302 146443560939231950 99857235897949258))) (.seq (.seq (.w4 53555078977493770 145178306435158094 335985627118112854 76439990895822) (.w4 321243275355430998 92115471544029194 35121779554848222 53555078977490562)) (.seq (.w4 126741695460610126 48202592171762603 43846236945712394 126743911757316714) (.seq (.w4 146860872671241366 241865149948693982 146301049635668966 324474765589548674) (.w4 55523375783317590 263814872291285030 204572531877973494 102672471071459134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 289008063830330215 203302429637419918 35114113170579479 184586340656676958) (.w4 78182649120859207 202597866003040998 97047318115717190 190494033973677558)) (.seq (.w4 204599303573804358 296604263196860661 309834493487284814 190492071087509514) (.w4 184299552966120774 146443560938837114 288972382354218058 97188012564482162))) (.seq (.seq (.w4 55805985508891786 320251361043875354 21745279928834310 233560104891130154) (.w4 184583158242678186 146443560938833902 99857236001496138 90572006334471066)) (.seq (.w4 324474769926726806 97463155786750682 204849661422536890 125754823644747390) (.w4 128708004590815419 193446884248061466 79026498660672398 191619903812344302)))) (.seq (.seq (.seq (.w4 87294840039609758 87366655032493886 296604263196860661 144476487359726158) (.w4 97884609008044466 191619968176952958 184299552966120778 269271852698768506)) (.seq (.w4 67627934667442602 193446884248061466 43845579725546382 79031652689707626) (.w4 329539592985972242 195139655239801610 71429908371281190 146443560939231950))) (.seq (.seq (.w4 99857236001496138 324474769926724506 4996213061360395 26389179033518226) (.w4 112242538588603130 14145679104872522 633342345019562 19633483084136450)) (.seq (.w4 18792863612731934 145174582644640254 130675434532048338 78182649120852479) (.seq (.w4 104363030411676390 257028090624677218 105062212295532014 298999540833264526) (.w4 245801951163261898 108864770239696222 190494033969224174 241440794239505734)))))) (.seq (.seq (.seq (.seq (.w4 99857235897947794 324192534701608530 71432051515005706 146860872802704090) (.w4 147145508829207450 43559507951592454 185563639241835874 19078861056705578)) (.seq (.w4 322367817765167410 89164700168028254 184581027943221766 146297922700647498) (.w4 241720100346045387 112804195825294050 55804091407862702 98026643606406690))) (.seq (.seq (.w4 104363030411545310 103094146747143522 192640379575537042 914946453740589) (.w4 319126357921333622 124910334282769594 130679222793736258 205127459880084667)) (.seq (.w4 273531372531944806 140814727207783894 123500081874800134 56227592377927414) (.seq (.w4 97463401592069258 105625162247112242 320251361043745718 322365094950543214) (.w4 108868000221037162 190071791443843566 35120207649772670 128988955478662042))))) (.seq (.seq (.seq (.w4 243556117169900402 71428740196143170 146865511321246426 105035245518262358) (.w4 127164165785060890 220192349935701430 322361633268241938 138701203836306026)) (.seq (.w4 92256243348216698 233558344025968146 124910463180018978 203300930655556734) (.w4 241859553671843906 130679222787965926 145178151793265430 257031732942016598))) (.seq (.seq (.w4 105062212295532014 92256385176249230 194716128555112942 122236712941717486) (.w4 269584980463887307 118860653764354778 105484424759019106 225400860979301290)) (.seq (.w4 190493999649723746 203302670012192158 105031229505998226 127164165785060890) (.seq (.w4 220192349935701430 144469447987107346 126736927995268966 247495989361186146) (.w4 122240402178122698 233561449018104586 231576866 0))))))))
def a22 : List (Nat × Nat) := [(741,348487031289007777324148171013332755808352),(663,2523130719742810547211688196430934030400256107897187500813680353166704683192585666500194820570793376165798030),(709,68009604277989589148827712),(565,41875550158098564999618449382212739235),(1006,41875550158098564999618442235252859037),(689,5192809424048773123343225361531037),(2321,103275461627794889532003751735700057477798201894510598),(620,1094415467366887472137139208349),(1766,244472667999857869239916619991139444922866492468003021781524347056832241873450095158128418820)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124910463180020633 203300930655556734 71428740196143170 99857236000447194) (.w4 120514062839910486 26529929372437510 39907751810893154 19069931838833406)) (.seq (.w4 298715965442039626 103238500543176022 217232176682569166 309559950458034198) (.w4 190357041743994350 184442111455597994 130682126020840914 145174475280289342))) (.seq (.seq (.w4 146443560923895166 190495318123420746 66078005339952542 117062887846906870) (.w4 251434143753905509 216987930515278862 281833325208470045 245802432216236498)) (.seq (.w4 184440290357217766 184584992246800682 71826929783931 13161208145317422) (.w4 143202024384955682 86346926734648018 191477650250860958 126315883854239002)))) (.seq (.seq (.seq (.w4 253826555541819238 63543377572731086 245520373124241662 190071791391284418) (.w4 254809691770131574 126317528770224426 313635744608129018 190071821458016670)) (.seq (.w4 14566941135050046 493219143025250 53411296366101986 109565610316599370) (.w4 68479411821022778 143909706199140902 81278242519058802 123505373157461490))) (.seq (.seq (.w4 147005935381192062 194997637892478242 145174475280287726 225396991213507966) (.w4 190495318123550354 57493327796966814 247495989433146022 146302252116679754)) (.seq (.w4 278319005872262674 130677904102328898 190071787103915262 225395517974448914) (.seq (.w4 146304395320039058 240033728654678510 107320560899295998 99011587161791626) (.w4 121669523689117718 111115212836506822 56227064047274058 67626117710417202)))))) (.seq (.seq (.seq (.seq (.w4 54959683619326674 105063749938514874 104363726303860090 99860835140701610) (.w4 203302682897095374 146301049641439298 190494038268252246 233563764150048066)) (.seq (.w4 281266703149999111 108722847238262114 33712643756982286 299560759844341234) (.w4 34696457396880574 299000983754179478 152354084425242126 52989066704623075))) (.seq (.seq (.w4 39195517257195970 208644660250744074 22172513157027107 204145913949783238) (.w4 634058684072922 25684782761181846 151367749316585006 189366153988606482)) (.seq (.w4 339074528768365842 72272542257059618 89585744338689490 191477907820054618) (.w4 131666751627657322 190351711526651866 233557802672132342 204145587521001126)))) (.seq (.seq (.seq (.w4 77476973178848218 55100412563752550 198660089599426642 124768432904672382) (.w4 152495435962715726 10312756711986818 87472470151856306 125469654977679566)) (.seq (.w4 1347518082524674 1196434018865322 495989267300654 152776898014019586) (.w4 53692393368781778 4151998749417922 127439919747895166 250870940396361486))) (.seq (.seq (.w4 124769798623792342 204145952603444458 152630865096418146 88319901699081110) (.w4 55243168655936430 54537445439112734 201185938315480198 2889188182004018)) (.seq (.w4 152495131257802558 152354084425242242 37937893982577670 298996882087809274) (.seq (.w4 152354084425242126 102955281805117443 129128846962793434 204003179218280894) (.w4 32303911501895338 233562312449401138 201185921135086510 198655614287548722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 133354970190778606 25833056961012742 125890922661609498 75231147847127166) (.w4 131662353572500718 126210193176077806 65234130179393965 28359478070415530)) (.seq (.w4 5559137279477134 126175713144021222 189649544612879918 88318960985380366) (.w4 203160704147981858 108723646234431182 12287642784697566 261138768296478034))) (.seq (.seq (.w4 150659749743493310 126736940881613006 131664041379962414 246083305944060150) (.w4 190350590724476298 204004781310938710 105202258272917162 4157895613548066)) (.seq (.w4 203158634179792766 152495131257803058 42719580996441730 53556422439047418) (.w4 268744970766456618 298997779738202362 55100412563756270 133357203514922582)))) (.seq (.seq (.seq (.w4 198656597807404686 254352493574689006 38495721047131194 213281772471226) (.w4 129127687287938346 250870940459672002 139541346548256334 137293219046558554)) (.seq (.w4 55100412576730030 154882591817408190 198652023694893362 152638510014467790) (.w4 187116188260045038 203160790298203374 152530440202294954 211108574863237))) (.seq (.seq (.w4 28499588380563262 52288604800353746 227081133726705110 229623702839561654) (.w4 61012396391995126 201192917636679202 189508768468505794 204005227987801358)) (.seq (.w4 71991166043362958 137576781233854250 139793900260757786 127438991951601322) (.seq (.w4 52426305746439698 42860588942688258 345730795006919478 69738640508263742) (.w4 54678208689277742 60870817049019930 123785010090018418 204004777015974382)))))) (.seq (.seq (.seq (.seq (.w4 192882924787013290 43702733341790022 227754830482446122 493541139880302) (.w4 52285585438605318 189503425391427694 148801700891006222 493979536926122)) (.seq (.w4 151645513720202662 189649544654823214 96900571916865110 63685592580294178) (.w4 62559477924694078 203160704147719706 50878004389906163 42855241948005634))) (.seq (.seq (.w4 69315122267226934 343760062250290722 55524149709441846 201185921135216162) (.w4 191901353017285102 192882924787013262 153759449235656518 139825505851609366)) (.seq (.w4 352576034348235 307592120981590194 151651925846461926 104648890433998370) (.seq (.w4 104922235030935146 55522693732436666 69737566572447250 258047787855448002) (.w4 154883914571909038 102951261646687666 139825505978623598 131949776994376046))))) (.seq (.seq (.seq (.w4 154041873297381182 189368043908304710 203020052684412174 318703880124044942) (.w4 122654918097704578 324474933114115882 299530949609461262 190351733062173750)) (.seq (.w4 52393682229986266 307588380064679382 39196260265821238 140108806218911566) (.w4 123504076278927130 189649544629918078 208649513577158322 61018379359035490))) (.seq (.seq (.w4 201185921135086030 203160626959159602 2607604760810858 32300312464264986) (.w4 166849410054524699 165864286289990314 214695942730748594 13303835398443210)) (.seq (.w4 75228828559282654 63692391638966062 55804937476965906 92118886101222958) (.seq (.w4 163753077934068306 161782697260945954 159812307997364710 164878986453127662) (.w4 153981530 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1541,11872392322417232433548874614418570429264556883189085514914335943289864330),(1744,95901146650174920207921761624965512187663707136751225996162358323638765305870),(1000,577184031175719357312054195652239064367144),(2305,8301953630171887632448),(1352,42207167359496842052498970324838375435),(1083,4868335439556712579114959404335168),(1627,2832390664126716281564055107063719371722694673),(1487,23478046445341973781762161108740902501698402582592),(1469,104502195498354736348491743138826378800656760667848881215048900685),(966,23204148666949667546752137663726426449440859070475),(1174,3605685634178657056885348843910663506439126097660429239614806471781728348601982987)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 166990113181995609 168819752071926422 33567435055862383 42995979386815746) (.w4 196967284101025958 171353099878994650 173182755949056786 175012390543889222)) (.seq (.w4 176419816968754042 178530935130231718 159390701140251614 158827789822530574) (.w4 157983394956645426 156998966976517194 182611673757454162 127302970242310466))) (.seq (.seq (.w4 172477943332282694 204004776871789786 173323922935453314 192041695366157646) (.w4 208649071170622690 188526767001772106 155167829143392606 338549558153778642)) (.seq (.w4 189363954932845674 55805856761189422 203020018262410798 206820570460133870) (.w4 122234251798586922 55241223088834558 192886927763637790 193766399611441458)))) (.seq (.seq (.seq (.w4 151085832203341709 26677504512820054 70388096631098 8383267255027114) (.w4 149825456759046954 37929816118599514 193729870865829710 345732130761676534)) (.seq (.w4 54679209416001298 32300935108036130 154890507442134930 188523752099615870) (.w4 203160356380939526 71991166115062626 152492799006412190 150349211958191110))) (.seq (.seq (.w4 278600323028426482 347665283709867818 149534464033227382 72556169014615790) (.w4 148832352878004406 492583399400870 127439391335450066 88315984500169066)) (.seq (.w4 34974951681886426 154883914573876010 299844030051721542 284509197412538974) (.seq (.w4 133634941780824070 233558060399661330 202738543347832074 122654918097702390) (.w4 198654695186959782 2886276283931231 32303301708943078 184581942866288318)))))) (.seq (.seq (.seq (.seq (.w4 233559924466981470 318706242468123886 152492811817260674 307758619923093311) (.w4 229623702961985845 55241326130039726 201192917636680938 11893912381003406)) (.seq (.w4 80019482124034566 341079603041207858 307727150496156906 208645523539170570) (.w4 52425537023184274 42722991075426306 153619171309192246 123784808029162910))) (.seq (.seq (.w4 273947516283290367 92119461535358134 26955500691064438 191902692985997558) (.w4 202736434409313934 35114100012386303 100841917304177407 71991630036146342)) (.seq (.w4 328130276709697782 31737332454200406 50876604188394410 37930056913978774) (.w4 154182001002745674 122234251895574822 187116196849978966 318709944603186406)))) (.seq (.seq (.seq (.w4 61121644297918082 206542673112796250 204002766861705662 277887748151416490) (.w4 149538209225442134 223851013514274070 88314532830055222 55381887494195354)) (.seq (.w4 233560001846248990 131947595295036682 276628811699951402 5418395479901126) (.w4 144330059111006358 39202380616110362 188382838516942042 137579276528588418))) (.seq (.seq (.w4 3874088603292910 144365505278447494 115899007548329313 201192917636680722) (.w4 115936442549868174 54679205120779965 120545359003321882 116181096623836730)) (.seq (.w4 348821659633516862 3874479449118878 154887208815627858 75374576889992718) (.seq (.w4 54962617145821642 349102546277302562 11193331261053914 36521612561555866) (.w4 33003978263823430 70375187349518 5418562958590118 283238921931527266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92256561198468530 139826824295682054 186973560834689014 34979152284423366) (.w4 137573091865992830 69137633863210222 92115827951732546 276628811661414278)) (.seq (.w4 5418395479901126 102949870020009122 70447146976220970 97463942742740354) (.w4 105485970946459186 206536028964064170 34981647495406014 233558060399398566))) (.seq (.seq (.w4 204004742655186118 198657194852422990 131488197967287658 334041255514937082) (.w4 34132880343113282 4157565132932594 129590409812840042 208647258579210009)) (.seq (.w4 125468147342675739 12455308526298626 492630618210458 33989153557512194) (.w4 140245150094918602 3735296725552978 139401399330312019 52987816885289590)))) (.seq (.seq (.seq (.w4 34410318050820250 256357224345043910 137996223585002774 129548937491451674) (.w4 189649548764579034 184581942706640514 129590409722271246 342344780127469925)) (.seq (.w4 149825456759054890 34836804127891290 12175336808687063 149819693090281210) (.w4 340800546327831830 137856645487460578 263396576866668206 106330254299964906))) (.seq (.seq (.w4 88314532830055802 55241167185709210 55100425402256858 284369370460128150) (.w4 184581942866286166 233559748245393222 198657164777559278 100841917304180551)) (.seq (.w4 123787303538337246 11473973244890559 10626060487435766 134193201589723578) (.seq (.w4 53551655880820506 190348649432155682 204005180760728010 80715142342710914) (.w4 2886104238593310 132786062932774614 256500135018309038 350651516668579514)))))) (.seq (.seq (.seq (.seq (.w4 263249804840607546 63968424715821498 339530206468441022 233557794008007734) (.w4 133634293202753154 88034994875573683 125471536349914270 70413842586258)) (.seq (.w4 42999187521471414 351080344262478734 341924543626546918 2889170816794850) (.w4 155032700769338262 132649160971066490 80716727172666678 204145952632014842))) (.seq (.seq (.w4 45950967433893390 183458486733570358 150379645051640211 150943608483942678) (.w4 13303822513546726 151645320186501522 231734657779044506 43709356134828602)) (.seq (.w4 189368658005533130 204145952603444494 285072426540671842 154887238907532930) (.seq (.w4 96907662964760470 100840096279235022 100558604083988182 279260306033024566) (.w4 116046337837695606 221742558096068822 183632870952211550 234965031678972117))))) (.seq (.seq (.seq (.w4 120544830934817034 38497305993481418 5559137242382882 124765950368226466) (.w4 184582814731670726 128986975562043698 225500578229848638 221300347309518)) (.seq (.w4 257908476130300118 149537848448188786 104226523393887098 63687650134657934) (.w4 88315984544072674 184578901875559106 275920572626048094 274094563155058598))) (.seq (.seq (.w4 204145952632020886 209351212577527310 324476466600415470 125468147342679975) (.w4 12455308721989122 492630618210458 33989153557512194 188523614748869578)) (.seq (.w4 132786062932383006 34171853061165366 1345589748367865 492626323112246) (.seq (.w4 254384030288379906 134194498704711514 34697595703465194 133634293202748310) (.w4 256500135018299498 249883256928378715 258788953078434934 0))))))))
def a24 : List (Nat × Nat) := [(2186,94905362875756291740131357),(191,6734265102104522331109343600287761),(1487,42706317700029979129478805483554406464),(511,5192853997748611133963725712793696),(823,5192928275058326740314889313861770),(977,191583867641928026926075413926482005041612351875965000),(879,4908882926696476335461664715587729),(2429,1569455043722663246205810525574169817441887180822474776640),(1636,212360124928767025582445663529078169337861),(2025,326708460919591635691750268185622990094400),(242,154161934660511289899437495493953175957871055438225420),(2006,343038524334618373827837773198759657947153),(1838,13804962184296310707291249095555658867147697781158163649129213382525870214)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72834564600177653 316456504009362314 341648570257056854 121252177608776978) (.w4 79871765249853470 72411991221013806 55522616412800606 88033998435321362)) (.seq (.w4 192042159266276518 125755145819854466 71007897766270238 218321716506987070) (.w4 120508831288197598 119278730195700618 115196905154741802 90427768396778514))) (.seq (.seq (.w4 181768756359629799 85927862460027934 189366347259520530 192042159237698826) (.w4 125186478125979274 76915444730367458 218354387246317578 125327414133594978)) (.seq (.w4 179938383031373506 177686518791214054 175997608799310762 174027228126450562) (.w4 172338331019711302 170227199973200658 168819786458796762 166990138953503406)))) (.seq (.seq (.seq (.w4 164738270418768510 163049369016930878 160797504776770058 159108594785128910) (.w4 157701181245428130 156715988773835118 223853401463393798 74242437563882074)) (.seq (.w4 79729545997650690 54678191482931906 106048925242295842 80294007890451770) (.w4 133210388641810954 207379504705636806 132504588100764618 124765950304784062))) (.seq (.seq (.w4 188522794302380526 186975944637224578 176701614082954046 203019236639053138) (.w4 187115823087424742 191196926842705182 132645170851812626 172478523006320746)) (.seq (.w4 156435943986496474 196544637834563922 203160626931899514 53551772091846975) (.seq (.w4 155022431500308198 155624556059235854 34168077612024777 263252424869481409) (.w4 22170215624284538 129273187920186874 118159301937302074 112804608142150542)))))) (.seq (.seq (.seq (.seq (.w4 55241167224245166 132506297409014182 340098705480556986 52989259996139234) (.w4 34410318050820250 256638699329749958 43703738252462650 189649548949788458)) (.seq (.w4 203020014042945158 34695628623124138 133634293202748310 198655695840411754) (.w4 111256224055794810 350657526328265170 351073725665840842 132786217555140442))) (.seq (.seq (.w4 155304860196866622 34692776577269866 133919547892371034 191056975278968534) (.w4 198655163462524838 318703880236112366 137612468145297026 71883864825335229)) (.seq (.w4 183169843271505433 37937916739913110 186974467046442482 153620717528880326) (.seq (.w4 272538822796804999 57632175636161494 32019464375830682 201192917770765854) (.w4 186973517989478502 133777182642607334 137715663194624270 97463417759831682))))) (.seq (.seq (.seq (.w4 118435164259950110 89301868523226310 186978989733349867 105064166534193563) (.w4 71715025491273310 89298952130208154 124341818063916250 36521612609526370)) (.seq (.w4 493588390282170 5840607914426390 345862542994636974 183178910102394358) (.w4 188523614639948146 102110680841524902 132083204418765702 153622096162654202))) (.seq (.seq (.w4 275180091368083274 31739419753258650 71850518635152358 137716320530009818) (.w4 111255262046426754 150521391962727934 28785384205127970 125890359811966458)) (.seq (.w4 338694028103714182 233558575692055606 189649544612746438 153618999369597926) (.seq (.w4 263223452097910402 105908033149806058 105063754186425906 102812272428784598) (.w4 191898681565448766 324474361836539722 102147359860925282 124341818233655513))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5418395460377186 197951308210700438 42995979432526055 231727450844761634) (.w4 31736550715099106 3167665257780422 184581942853308074 316312136156680462)) (.seq (.w4 12033409806044622 13018378739187714 120545547965501322 92256741758799050) (.w4 105204976984463110 197948963236678094 154883914573878782 284509197412540274))) (.seq (.seq (.w4 132083204418767702 153619171337242618 209351212402675418 204145952716691950) (.w4 209386852086522722 201186097288119829 183455085049223550 7389818839078542)) (.seq (.w4 50174282589996362 38492813358728254 211125559952794 52285585438737874) (.w4 34697874844225814 189368000915248314 208644660250744074 151644646174004771)))) (.seq (.seq (.seq (.w4 222725345330663578 39197252457530830 286613576645543458 187117618454011794) (.w4 124488508412204298 208644660194379758 154040301478284690 75648123613580702)) (.seq (.w4 56650054091220578 61152115926830018 65092821437712066 230495284832573846) (.w4 52285027086304737 246083271636747202 61012911720176014 55104359592173822))) (.seq (.seq (.w4 199361685451644882 188524993329826650 202738577707570442 198654763902244494) (.w4 122937939262638326 192919642536477914 34692776751861437 133638072915666350)) (.seq (.w4 129130375924747710 198653144698264046 208644960899077483 1901358425085475) (.seq (.w4 28359117153436398 189790290633359610 343473471816109579 3029715151824018) (.w4 32303306003120246 339397178663309030 191195956241043766 233556054683620662)))))) (.seq (.seq (.seq (.seq (.w4 80750597292623854 270994605938643165 4153617857059002 297171482353664918) (.w4 276341835924440606 133917739738668946 192885445955755682 188524993225362846)) (.seq (.w4 202742078118503430 198655618605582318 304068929369183595 33144638464923978) (.w4 52707806444453902 39198601043715682 55102993792565358 188382838510001838))) (.seq (.seq (.w4 203160751517930762 122236875966320214 304029120251104982 493592706096822) (.w4 52285585438605318 188382838326232154 208644660250744074 58627734919152610)) (.seq (.w4 65092099959360058 71430462270016946 52390491153043030 52288540650440150) (.seq (.w4 127448191770759382 64534583073777274 70019131778074242 96899828833651150) (.w4 33145364334055302 123358717182282550 31463279250841142 233557940119998746))))) (.seq (.seq (.seq (.w4 202738139620775110 71428074428110474 208644660188352086 45952405958790546) (.w4 127444772928816082 102247471162788766 276346740713393770 204004777015973462)) (.seq (.w4 154887973414180494 188523928170209534 67204906162228843 124484376530716538) (.w4 34411718259017595 189649548945196494 97462859456419626 127444781534612410))) (.seq (.seq (.w4 92121828085012834 129271478429352010 190351415285847346 184578274964210582) (.w4 122659088431383422 188524993270451602 31496075432367746 51695118937169813)) (.seq (.w4 151645320188206810 344744511715086490 54960053033175498 102397009039001402) (.seq (.w4 33145312886200510 233557665122813018 71430462417343754 183455080642580182) (.w4 343647095963980082 0 0 0))))))))
def a25 : List (Nat × Nat) := [(548,153820923629266435840629826262529453686795),(1105,623983440440546782689855397917),(510,42540204765375164959252611441334820960),(1487,4868335439556712444003672048336960),(877,4077242228085631985875631317557254),(1637,329430720159195296824108471783596544319584),(1416,42207167352069201816786688675443630091),(898,22931718513238831606612478787105947659),(573,23386535308833093562180643774997489106711644594240),(1370,39881403920848588341228541824545128512),(235,42207167359496842052494465073057767434),(478,91056580346517413264300863441891098762),(1624,42205585299359804342535222204630704139),(223,192330786088274124755504120439130130774766829548724296),(2159,5192896089523335426695180185583712),(2441,104500839423687064736596789852833446745751910267355223087978373137)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 50429692759709481 52285508128933278 127300947360154818 222860989036040474) (.seq (.w4 263814090656123814 64538710732644094 343614844955330178 189508807143261402) (.w4 204145583237305614 233556041746031038 263251175022175783 204005292519787446))) (.seq (.w4 19184797781792426 5144101662950814 102391223660118822 233557665122820086) (.seq (.w4 34977343994271362 183490526995747934 151650242461241221 105209323743416474) (.w4 100840096271501774 92262737508769334 303931249869268518 71431402963013286)))) (.seq (.seq (.w4 256603704818341390 132792797523414566 208649410348647922 34727960978986626) (.seq (.w4 57635130553475641 106048903720273798 350517196861802010 133071154392140262) (.w4 34700546294097438 129271478308110442 32305084173721598 184581942866289086))) (.seq (.w4 188384255691132630 203160425225983214 209349193813271394 31495899457196270) (.seq (.w4 271978076138965037 75233406999929870 194010486865463530 104648748744642782) (.w4 228636320114746922 107032670292084770 67767533824314286 3735910874416218))))) (.seq (.seq (.seq (.w4 54678217210658890 122656996836836898 55670745588239762 284501895766017550) (.seq (.w4 184586491224727214 275919932705150438 198656851095523602 204431104058792430) (.w4 204145926833772198 71430462537537198 50425440564090686 52004028857255326))) (.seq (.w4 151789270312092454 222725345511018654 55241326130039726 284364366606698014) (.seq (.w4 276062950841849430 129130375859345814 189369418147237310 203160790172636426) (.w4 153619050972780202 125900147162584706 186413295308443806 199080261853581494)))) (.seq (.seq (.w4 45816076455839122 494120960459666 52004110461894662 104642954833101654) (.seq (.w4 88315984500170262 139966552514561554 276346740713391630 188242096726679442) (.w4 204004777015973126 133773162567767694 208647267242279910 42717579513499026))) (.seq (.w4 203195935827628326 232151080828997769 494120997692494 52004110461894662) (.seq (.w4 104642954833101654 88597455357943318 55804091416512586 67907914811115050) (.w4 189649548807053870 208645506372802214 65094208846893350 224693956444456843)))))) (.seq (.seq (.seq (.seq (.w4 46092392898959814 18085353517422058 211293110600090 3308007649649510) (.seq (.w4 188382868561531038 42717858575357166 237636106205960639 36099391261180570) (.w4 173464260992635734 171634622102704950 169945862434657022 196686010991055746))) (.seq (.w4 168538530499466130 167553402439668650 166709007573521354 165583137730663394) (.seq (.w4 164598009670734850 182189688895509542 148976200001857042 225257434853347882) (.w4 36381373201847034 12033340886418710 196123679471506462 492600536929438)))) (.seq (.seq (.w4 231304409626902530 51018888179946542 77479399737984422 55241132820994374) (.seq (.w4 100560820297075842 272124719141817138 67913683051945582 189368039570083286) (.w4 204145518799426826 173323922962584394 192041695366157646 188242586330666210))) (.seq (.w4 172479042643496402 208649552164881382 162767885337300370 160516021209862658) (.seq (.w4 158967853001544134 157278960190296478 155730796277076330 155167824893517682) (.w4 161500350525019602 57071806866593006 154888681963587818 122938905624908926))))) (.seq (.seq (.seq (.w4 125752886592213286 202737040147289742 340657200536721902 54678191473625026) (.seq (.w4 346433838324325514 139966243280062250 231867767340075094 154324855881797938) (.w4 129130388744507686 125754802222340590 153620601514035182 197352981887915650))) (.seq (.w4 38492864903709478 303500563289671066 3308643109512038 263257742067568858) (.seq (.w4 67627595199750702 206534250681665050 188382838496496474 35117802433353382) (.w4 303927332929474218 184584343542763226 100808860146667790 184585520580725954)))) (.seq (.seq (.w4 204005180783925034 202736434408789674 3308007716329095 96899064500916382) (.seq (.w4 127300182857552166 305197548085906226 188382838511569470 153622001671799782) (.w4 71430462365311422 127306319429605870 3308643109505934 263814090656254886))) (.seq (.seq (.w4 64538710732644094 202876892743534210 132083204532937150 154182001002748310) (.w4 152495457463375534 324476028391201262 318706272409425574 7951974297343618)) (.seq (.w4 268323058983308762 33706965852955022 50878158966554642 37929635767715206) (.w4 139038866 0 0 0)))))))
def a26 : List (Nat × Nat) := [(1440,594279228461512749508140269632),(1060,306872372415276695036085416460943698451750696147663758983980809700160503808180261389130703531319264116747)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 36).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27e04fbc9f713ed27d842848359030203a3fe87ea0fa81ba2356867d0c6f18a22c985438a8614e629c05320a61149026744ce099b132825584a7894d1256246c41507eb0f941f203df078a0e701c7c35c06690cc016cc29f053c0a7614e8288050b0a12142028182d605a60a7811c8109014e011800b0014 else 0x286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f1) else (if page < 3 then 0x28e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431 else 0x296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca391471)) else (if page < 6 then (if page < 5 then 0x29e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1 else 0x2a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f1) else (if page < 7 then 0x2ae255c0ab7956e2ada55b0ab5956a2ad255a0ab395662aca5590ab195622ac25580aaf955e2aba5570aad955a2ab25560aab95562aaa5550aa995522aa25540aa7954e2a9a5530aa5954a2a925520aa395462a8a5510aa195422a8254fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca991531 else 0x2b6256c0ad795ae2b5a56b0ad595aa2b5256a0ad395a62b4a5690ad195a22b425680acf959e2b3a5670acd959a2b325660acb95962b2a5650ac995922b225640ac7958e2b1a5630ac5958a2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb95762aea55d0ab99572))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2be257c0af795ee2bda57b0af595ea2bd257a0af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b2 else 0x2c6258c0b17962e2c5a58b0b15962a2c5258a0b1396262c4a5890b1196222c425880b0f961e2c3a5870b0d961a2c325860b0b96162c2a5850b0996122c225840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afb95f62bea57d0af995f2) else (if page < 11 then 0x2ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d963a2c7258e0b1b96362c6a58d0b199632 else 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b399672)) else (if page < 14 then (if page < 13 then 0x2de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2 else 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f2) else (if page < 15 then 0x2ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732 else 0x2f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb99772)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d22fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b2 else 0x306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f2) else (if page < 19 then 0x30e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc251849308e6114c22184330846104c20183f307c60f0c1d983a307260e0c1b9836306a60d0c199832 else 0x316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b1875)) else (if page < 22 then (if page < 21 then 0x31e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5 else 0x326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f5) else (if page < 23 then 0x32e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935 else 0x336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb1975))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x33e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5 else 0x346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f5) else (if page < 27 then 0x34ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6734cc6994d321a6334c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a2693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35 else 0x35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a40d479a8e351a6a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a78)) else (if page < 30 then (if page < 29 then 0x35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc else 0x36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd) else (if page < 31 then 0x36fe6df8dbe9b7c36f66de8dbc9b7836ee6dd8dba9b7436e66dc8db89b7036de6db8db69b6c36d66da8db49b6836ce6d98db29b6436c66d88db09b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d else 0x377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b80))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0 else 0x38867108e209c40387e70f8e1e9c3c387670e8e1c9c38386e70d8e1a9c34386670c8e181c2f385c70b4e159c2a385270a0e139c26384a7090e119c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c01) else (if page < 35 then 0x3908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c49388e7118e229c44 else 0x39967328e641cc7398c7310e619cc239827300e5f9cbe397a72f0e5d9cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c893910721ce431c85)) else (if page < 38 then (if page < 37 then 0x3a267448e879d0e3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce789cf039de73b4e761ceb39d2739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd0399e7338e669ccc else 0x3aa8754cea91d513aa0753cea71d4d3a98752cea51d493a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d343a6674c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7498e929d243a467488e909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d14) else (if page < 39 then 0x3b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d743ae675c8eb89d6f3adc75aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d55 else 0x3bb47764eec1dd73ba8774cee91dd13ba0773cee71dcd3b98772cee51dc93b90771cee31dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d98))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3c367868f0c9e183c2e7858f0a9e143c267848f089e103c1e7838f069e0c3c167828f049e083c0e7818f029e043c067808f009e003bfe77f8efe9dfc3bf677e8efc9df83bee77d8efa9df43be677c8ef89df03bde77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb else 0x3cc47980f2f9e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5878acf151e293c50789cf131e253c487888f109e203c3e7878f0e9e1c) else (if page < 43 then 0x3d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f419e823d027a00f3f9e7e3cfa79e8f3c9e783cee79d8f3a9e743ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e63 else 0x3dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea9)) else (if page < 46 then (if page < 45 then 0x3e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee9 else 0x3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfa99f523ea27d40fa79f4e3e9a7d30fa59f4a3e907d1cfa31f453e887d0cfa11f413e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f29) else (if page < 47 then 0x3f5c7eb4fd61faa3f527ea0fd39fa63f4a7e90fd19fa23f427e80fcf9f9e3f3a7e70fcd9f9a3f327e60fcb9f963f2a7e50fc99f923f227e40fc79f8e3f1a7e30fc59f8a3f127e20fc39f863f0a7e10fc19f823f027e00fbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d else 0x3fec7fd0ff91ff03fde7fb8ff69fec3fd67fa8ff29fe43fc67f88ff09fe03fbe7f78fee9fdc3fb67f68fec9fd83fae7f58fea9fd43fa67f48fe89fd03f9e7f38fe69fcc3f967f28fe49fc83f8e7f18fe29fc43f867f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x407280e101ba036406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc1ff7 else 0x4110821d04320854108820d0412081410081f903ea07c40f681e903ca07840ee81d903aa07440e681c9038a07040dc81b1035206840cc8195031a06240c2817d02f205d40b6816902ca05740ac8151029a05140a0813d027204c409481250242047408c811502220434084810501fa03e407a80f101da03a) else (if page < 51 then 0x41968329064a0c8418e8319062a0c441868309060a0c0417e82f905ea0bc417682e905ca0b8416e82d905aa0b4416682c505820af415a82b1055a0aa4152829d05320a54148828d05120a14140827d04f209d4138826d04d20994130825d04b20954128824d04920914120823d047208d4118822d0452089 else 0x421a8431085a10a42128421083a106420a8411081a1024202840107fa0fe41fa83f107da0fa41f283e107ba0f641ea83d1079a0f241e283c1077a0ee41da83b1075a0ea41d283a1073a0e641ca839107120e141c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd)) else (if page < 54 then (if page < 53 then 0x42a8854d0a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0213f427c84f509e213b427484e509c2137426c84d509a2132426284c1097a12d425884a9094a128424e8499092a12442468489090a11f423c847108da11a4232846108ba116422a8451089a11242228441087a10e else 0x432e86590ca2193432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d10b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab2155) else (if page < 55 then 0x43b287610eba1d643aa87510e9a1d243a287410e7a1ce439a87310e5a1ca439087190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198 else 0x443e887910ea21c4434886510c2217442c885510a221344248841107a20e441a8831105a20a4412881d10322054408880d1012201440087f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f6a1ec43d487a50f421e743cc87950f1a1e243c287810efa1de43ba87710eda1da))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x44de89b9136a26c44d689a9134a26844ce8999132a26144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224c44968929124a248448e8919122a2444484890511fa23e447a88ed11d2239446e88d911aa231445e88b9116a22c4450889d11322254448888d1112220 else 0x45768ae515c22b6456a8ad1159a2b2455c8ab1155a2a945508a9d15322a545488a89150229f453c8a7114da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289dd13b227444e689c9138a270) else (if page < 59 then 0x46048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd5179a2f245e28bc1177a2ed45d68ba9174a2e745cc8b91171a2e245c28b8116fa2de45ba8b7116da2da45b28b6116ba2d645aa8b4d16922d145a08b3d16722cd45988b2d16522c945908b1d162a2c445868b09160a2c0457e8af915ea2bc else 0x46948d251a42347468c8d151a1a342467e8cf919ea33c46768ce919ca337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95192232346448c85190231f463c8c7518e231b46348c6518c2317462a8c51189a31246228c41187a30e461a8c31185a30a46128c1d182a303)) else (if page < 62 then (if page < 61 then 0x583cb6c16deada05b12b64d6dbaa095aa496855cba6af5a5497dd3e1aa0a575aae99594ac2547e28e211c3a38547048df91bea37b46ec8dd51ba237346e28dbd1b7236d46d88dad1b5236946cc8d951b2236346c48d851b0235f46bc8d751ae235b46b28d5d1ab235546a88d4d1a8a350469e8d391a6a34b else 0x5540b4056d227f955d6b5855bea5dc486cb03d50026c2484890c9234a59e56baab412e6ac92568cb6216b124d0587293295a1ac6c54c698996142bf357169bb948aa9144e68b14d324a53754eeb7093202c034824b2c96bc2a0e577eb1b5655adc45b50b6ad53fa92a54cab2e5229a4cd4d4c933926da643) else (if page < 63 then 0x4e5492c963eaa4e5276b3d13edaac353f0997d68226a44fc298a1345271e59b0b20d2c4a631556e9889308a59f5880ad0137b25b65a1897f55982d5150089c056a7258e55dab1494e82ce25918a7ed52127bd5580ab6d578296e5582b50d238252754b89b1d2e5a7bc54d0908d65f2a9a5710957d5c32625 else 0x502ea64d6312a4b4ba29379318277552f69d812f8a8444c2eaf2552ba762))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9203 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9203)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 16, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4048) : wantedMask i=outRhs i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
    · by_cases he0_8 : i<512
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
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
      · by_cases he8_12 : i<768
        · by_cases he8_10 : i<640
          · by_cases he8_9 : i<576
            · have h := outPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
          · by_cases he10_11 : i<704
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
            · have h := outPg11 ⟨i-704,by omega⟩
              rw [show 704+(i-704)=i by omega] at h
              exact h
        · by_cases he12_14 : i<896
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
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
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := outPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases he18_19 : i<1216
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := outPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
        · by_cases he32_34 : i<2176
          · by_cases he32_33 : i<2112
            · have h := outPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := outPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := outPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
          · by_cases he42_43 : i<2752
            · have h := outPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_46 : i<2944
          · by_cases he44_45 : i<2880
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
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
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := outPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := outPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := outPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
      · by_cases he56_60 : i<3840
        · by_cases he56_58 : i<3712
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · have h := outPg57 ⟨i-3648,by omega⟩
              rw [show 3648+(i-3648)=i by omega] at h
              exact h
          · by_cases he58_59 : i<3776
            · have h := outPg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
        · by_cases he60_62 : i<3968
          · by_cases he60_61 : i<3904
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1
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
