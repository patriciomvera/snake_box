import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3100c002ec0b202bc0ae02b00a702980a402880a10254094024c092024409002280890220087021808101ec07a01bc06e01b406c01a8063018405f017805d0170059015c055015004d012c04a012004701180450110043010803f00f403c00ec02e00a0024006c01a00640180058014 else (if page < 2 then 0x50c142050414004fc13e04f413c04ec13a04e413804dc13604d413404cc13204c413004bc12e04b412c049c124048c11d043410b04281090420104040810104000ff03f00f503d00eb03a00e703980dd03700db03680d9035c0d603540d4034c0d203440d0033c0ce03340cb03200c5 else 0x7941e4078c1e207801d807581cd072c1ca07241c8071c1c6070c1c207001bf06f81bd06dc1b606c81b106c01a806901a306841a006681990660197065819506501930648191064018e063418c062c186061018105bc16e05b016b0590163058415f057815d055c14d053014a0514144)) else (if page < 5 then (if page < 4 then 0x9902630988261097825d097025a0964258094024e0928249091423c08e823908e023708d423408c423008bc22e08ac2270890221087421b086421808442100828203080820108001ff07f81fd07f01fb07e81f907e01f707d81f507d01f307c81f107c01ef07b81ed07b01eb07a81e8 else 0xb502d30b482d10b342cc0b2c2ca0b242c80b1c2c60b142c40b0c2c00af82bc0aec2b80ad82b50ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90a9c2a60a942a40a8c2a20a8429f0a7829d0a702960a542920a3c28609e027109c026f09b826d09b026b09a826909a02670998265) else (if page < 6 then 0xeb03ab0ea839e0e7039a0e643980e5038a0e243880e1c3860de43780ddc3760dd43730db836d0db036b0da83690da03600d7c35e0d4434f0d3433e0cf43350cd03310ca03270c983250c903140c4c3060c143040c0c3020c043000bf82fd0bf02fb0be82f90b942e40b7c2dc0b5c2d6 else 0x1114444110c442110043e10f043a10e443810dc43610d443410cc43210b442c10ac420107841c106c416103040b102840910203fc0fe83f90fe03f70fd83f50fd03f20fc43f00f5c3d20f3c3ce0f343cc0f2c3ca0f243c80f1c3c60f043c00ef03b90ee03b70ed83b50ecc3b20ec43b0))) else (if page < 10 then (if page < 8 then 0x13404ca13244c213044bf12f84bd12f04bb12e84b912e04b612d44b412cc4b212c04ae12a84a912a04a712984a212844a012684961250493123848d1224488120c47e11f047b11e847911e047611d047311c846d11a0463116c4581150451114044f113844d113044b11284491120446 else (if page < 9 then 0x1584560157c55e1574551154054e1534546150454014fc53e14f453c14ec53a14e453814dc5231488521147c51e147451c146c51914605171458515144c5121444510143c50e143450c142c50a14245061414504140c4fe13f04f613b84ed13b04eb13a84e913a04e713904e213844e0 else 0x17e85f917e05f517d05f317c85ef17ac5e517905e317805d9175c5d117405c8171c5c517105c317085c116fc5bb16d45b316c85b116b85ad16a85a8169c5a01678591164058f163858d161c5851610583160858115fc57e15f457c15e056d15b056b15a856915a056715985651590563)) else (if page < 12 then (if page < 11 then 0x1a0468019f067719d467419cc67219bc66e19b466c19ac668199c66519906631988661197c65e197465c1968659196065719506531948651193464c192c648190463b18e063318c863118c062f18b862c18ac62a18a4628189c6251880614183460b182060118005ff17f85fd17f05fb else 0x1c7471c1c6c71a1c647181c5c7161c547141c4c7121c4470c1c2c70a1c247081c1c7061bc46f01bbc6ee1bb46e71b986e51b906cc1b2c6c61b006bf1af86bd1af06bb1ae86b91ae06b71ad06b31ac86b11abc6ab1a9c6a41a8c6a21a786991a586951a486911a3c6891a1c6861a10683) else (if page < 13 then 0x1e507921e447901e3c78e1e3478c1e2c78a1e207871e187841e087811e0077f1df87791de07771dd87701dbc76b1d947631d8475f1d647571d587551d5074c1d287481d1c7441d0c7421d047401cfc73e1ce07361cd07321cc472f1ca87291ca07271c987251c907231c887201c7c71e else 0x208c8222084820207c81d20508122040807201480120007ff1ff47fb1fe87f91fe07f71fd87f51fd07f31fc87f11fc07ef1fb87ed1fb07eb1f707db1f687d81f5c7d61f547d41f487d11f407ce1f347cc1f2c7ca1f207c71f187c51f107c31ef87bd1ef07bb1ee87b91e7c79b1e58795)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x23408cf23388cd23308cb22f08bb22dc8b622b08ab22a88a922a0899225c8952250892223c88e223488b2228888221c8852210883220887521d087321c887121c086f215c85621508532148851214084f2124848211c846211483920e083620d483420ac82a20a4828209c8262094824 else (if page < 16 then 0x2598965259095e257495c256c95a25649572554954254c9522544950253c94e2534941250093e24f493824bc92e24b492c24ac92a247491c246c91a2464918245c9152450913244890523ec8f923e08f523c48f023bc8ee23b48eb23a88e923a08e1236c8da23648d823588d523508d2 else 0x27f09f927d09f327bc9ed27ac9e7278c9e227849e0277c9de27749db27649d8275c9d627549d427409cf27349c826f09b926d89b026b89ad26b09ab26a89a926989a5268099f267899d267099b2668998265c995264c992262498425f497c25ec97325c897025bc96e25b496c25ac96a)) else (if page < 19 then (if page < 18 then 0x299ca662990a632988a612980a5f2978a5c296ca5a2964a532944a50293ca4e2934a4c2928a462914a44290ca422904a4028fca3d28f0a3b28e8a3928e0a3728d8a3528cca3228c4a3028bca2e28b0a2928a0a272898a132848a112840a0f2838a0d2830a0a2824a08281ca0628009ff else 0x33a4ce43384cde3364cd4333ccab328cb242c88b212c80b1d2c70b1b2c68b132c38b092c0cafd2bd8af12b30ac32aeca8f2a38a8d2a30a8b2a24a872a18a852a10a832a08a812a00a7f29f8a7d29f0a7b29e8a7929e0a7729d8a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68) else (if page < 20 then 0x3cfcf373cd8f353cd0f333cbcf2e3cb4f283c8cf1e3c64f163c50efb3be8ef93be0ef73bccef23bc4eec3b9cee33b7ceda3b54dce3734dcc372cdc83718dc536ecdb636c4dab3698da13594d64358cd60357cd5e3574d573548d4d351cd4234f4d38344ccf633d4cf433c4cf033bccee else 0x428107e4169058415d04a41250484115044410d04240fd03e40f103840dd036406d01a4065018405d014404d0124044ff73fd8ff53fd0ff03fbcfee3fa4fd03f3cfca3f24fc83f0cfbe3e94fa33e88f9e3e74f9c3e58f903de8f723dc4f703dbcf6e3dacf6a3da4f683d84f5b3d58f51))) else (if page < 24 then (if page < 22 then 0x50d943550d143350c943150bd42e50b542b50a5428509d42650954245089421508141f507941d507141b506141750554145045410503d40e503540c502d40a5025408501d405500d3fe4ff53fc4fed3fa4fe53f84fdd3f54fcd3ed4fb13eb4fa93e94fa13e74f993e54f913e34f890a1 else (if page < 23 then 0x52614975259492524148f523948d522148752194855211483520948151f947d51f147b51e947651d146b51a946951a14665189461518145f517945d517145b5169459516145751594555149451514144e513544c512d44a5125448511d44651154445109441510143d50f143b50e1437 else 0x54a15275499520547d5175455511543d50d543150b54255075415504540d50153f54f453c54f053bd4ee53a54e753914e053754dc53554d4532d4ca53254c8531d4c653154c4530d4c253014bf52f54b552d14b352c94b052bd4ad52ad4aa52894a1528149f527949d527149b5269499)) else (if page < 26 then (if page < 25 then 0x58015fe57f15e557915e2576d5da57655d757595cc57255c256fd5ba56d15b156a95a656955a4568d5a1567d59d5655593563558c560958155f957755d557155b556c55a95675599562558555d557155955615575559554554554b552154054fd53954d553354c953154c152f54b552c else 0x5ac96af5ab56ab5aa56a75a956a25a8569d5a716935a456905a3d68e5a3568c5a1d6845a0d6825a0167b59e567559d167359c966f59b1669599d665599165f597965c5961657595164d591563f58f563758d963558d163158c162d58ad62a589561d587161a585961158316095811601) else (if page < 27 then 0x5d4174e5d3574b5d257435d017375cd97335cc97315cbd72e5cb572c5ca17215c7d71e5c7571b5c617175c517135c497115c4170e5c3570b5c297095c217045c0d7025c057005bf16fa5bd56f25bbd6ed5bad6e75b956e45b856df5b6d6d65b516d05b3d6cd5b196c05af96bd5aed6b6 else 0x607d81c606d81a6065814604d811604180a602580860118035ff57fb5fe57f75fd97ef5f9d7e05f757db5f697cc5f1d7c65f097be5ef57b75ed57b15e8d79d5e557945e4d7905e3d78c5e2d7855e1177f5df177a5dd17735db976b5da97685d917615d8175d5d7175b5d617575d59752))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x641590264058f863cd8ee63a18e763998dd63418ce63358c963218c763198c262f18ba62d98b4629989d62718986255894624188f6239883620988161e987361c587061b5869619d86461758596161851613984d61318496119844610d84060fd83d60cd82f60b582c60a98296099821 else (if page < 30 then 0x67219c567099bd66ed9b866c59b066a99a5668599f667999b6651992663d98d663198a662598565f997d65e997965d597265c196d65b196b65a1967659195f6559955654994d652d94a6521941650193764c593064ad92964a19276495924647991c646991964599136445910643d90b else 0x6a71a9a6a61a946a49a8e6a29a886a1da826a05a8069f9a7c69eda7669c9a7169a1a626981a5e6971a5b6959a556951a4c6921a476919a3f68f9a3c68dda3568c9a3068bda2a68a1a20687da1d686da1a6861a146839a0c6829a0167ed9fa67e59f067bd9e7677d9db67619d2672d9c9)) else (if page < 33 then (if page < 32 then 0x6d75b5c6d5db556d51b516d41b4e6d35b4b6d21b476d15b396ce1b306cbdb2e6ca5b236c89b136c45b106c1db056c09aff6bf9afa6be1af26bbdaee6badae96b91ae26b81ade6b71adb6b5dad56b39acd6b11abe6af5aba6ae1ab56ad1ab36ac9ab06ab1aaa6aa1aa56a91aa36a89aa1 else 0x70fdc3a70e5c3770c5c2d70a5c28708dc20707dc1e705dc157051c0e7031c0a6ff9bfc6fedbfa6fe1bf46fcdbf16fc1bef6fa5be66f95be46f8dbe06f7dbdb6f69bd86f59bd56f4dbc06ef9bbd6eedbba6ec5bb06eadba96e89b9f6e75b9a6e65b916e29b896e1db836e09b776d95b61) else (if page < 34 then 0x7485d1d746dd1a7465d177445d0f7435d0b741dd0473f5cfb73e5cf873b9ced73b1ceb7399ce4738dce27369cd57335cc872edcba72e5cb872ddcb472cdcaa729dca07265c987235c8b7215c7b71e9c7171c1c6f71b9c6d71adc6a719dc667189c617155c517141c4d7129c487111c42 else 0x77a5de67785ddf7765dd3773ddce7731dcb7705dc076eddba76e1db476cddad76b1dab76a5da57689da1767dd9d7669d99765dd927645d8f7635d8a7625d887615d84760dd7f75f9d7c75ddd7675b5d647585d5d7561d567555d4f7525d467515d427505d3c74e1d3674c1d2f74b9d2d))) else (if page < 38 then (if page < 36 then 0x7a71e9b7a65e987a59e957a45e907a39e887a19e847a0de8279fde7e79e9e7779d1e7279c5e6c79a5e677999e637971e5b794de527945e4e7931e4b791de467915e4378fde3e78e5e3778d9e3278c5e2b78a5e267875e1c786de1a7845e0e7835e087819e0477f9dfc77d9df577c9dec else (if page < 37 then 0x7c9df267c95f237c85f207c7df1d7c71f1b7c69f197c59f117c35f0b7c1df067c15f047c09efe7bf5efc7bedef77bd9ef27bc5eed7badeea7ba5ee27b85ee07b7dede7b65ed67b51ed07b31ec87b1dec57b11ec37b09ebc7aedeb87addeb67ad5eb37ac9eab7aa9ea67a95ea47a8de9d else 0x7f1dfc67f05fbe7ef5fb87ed5fb47ecdfae7eb1fa87e99fa37e81f9c7e65f977e59f937e49f917df9f7d7df1f7b7de9f797dd9f757dd1f707db9f677d91f637d81f5d7d6df5a7d65f587d59f557d4df527d45f507d3df4e7d35f487d1df467d15f447d05f3f7cedf397cd1f327cc1f29)) else (if page < 40 then (if page < 39 then 0x8272099825e0938246090823208b821a07e81f207581c206b817605b816a059815a054814a051813e04c8122043810603e80e603480ce03180be02d80aa029809a01280360077ffdffe7ff5ffc7fe9ff97fe1ff17fb5feb7fa9fe97fa1fe67f8dfe07f5dfd57f51fd07f35fcc7f2dfc8 else 0x85aa1698592162857e15e857215a85661568536148850e13a84e613784da13384ba12d84b212b849e123848611c845a115844a10f843a10c842a0f983e20f783d20f283c60e983960e383860df83760dc836a0d2832a0c6830e0bf82ee0b382ca0b182b20ab82a60a282860a0827e09d) else (if page < 41 then 0x886a2198862216884a20f883a20d881e203880a20187f61f887de1f687c61ef87b61e987a21e587921e187761dc87621d287461d0873e1cd872a1c987161c4870e1c287021bc86e21b686ae1a6868219e867619c8666194864a191863a18b8626188861618085ee17785da17585ca16e else 0x8bca2f18bba2ed8bb22e78b9a2e08b7e2db8b6a2d78b5a2d38b422cc8afe2ba8ae22b68ad22b18abe2ae8ab62ab8aaa2a98a962a48a8629c8a6e2978a5a2958a4228d8a2a2898a1227d89e227689d627289c626989a2263896e25a895e2568956253892e24088fe23788ca220887221b)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x906240d9032404900e3fa8fe63f88fce3ef8fb23e78f923e38f6e3da8f3e3ca8f0e3bd8eea3b98eda3b28ec23ad8eae3a98e9a3a18e8239f8e7239b8e5e3938e3e38e8e263838dde3748dce3618d5e34f8d3a34a8d1e33e8cea3398cde32e8cae3278c6e3178c563148c263018bde2f5 else (if page < 44 then 0x939e4e3936a4d7935a4d593524d393464c8931e4c292fe4be92f64bc92ea4b592c64ad92a24a3928a4a0927e499925a4959252491923e48e923648c920648091fe47e91ee47a91e647591ca47091aa468919e466918e462916a455915244d9112443910643d90d643290c242d907641b else 0x985e616984a611983660b980e5ff97de5f697d65f497ce5f297b25e697965e2975e5d497225c096fa5b996e25b396be5a9963a58d961a585961257c95de57695d65709582554952a548950253894de53594d253394ca53194b652a9496513944650d942e50993ee4f693c64ed93aa4e8)) else (if page < 47 then (if page < 46 then 0x9a7a69a9a4a6919a3e68e9a226879a1a6849a0668099e267799d667499ca67099be66e99b666c99a2667999a663998665b996a656994e651994264f993a64d993264b992a64999226479916644990e642990263f98fa63898de63598c262e98b662c98a26279896620987e61e987661c else 0x9e667979e5a7949e4678c9e267829e0277f9dca76d9d6e7599d5674d9d2e7409cea7349cc272f9cb672c9cae72a9ca27249c8e7229c8671f9c7a7159c4a7099c1a7019bfa6f69bca6ee9bb66eb9b9e6e39b826de9b726da9b466cd9b266c39b0a6c19afa6b99ace6a89a9e6a69a8a6a0) else (if page < 48 then 0xa1e6877a1da872a1c286ea1b686ca1aa869a19e865a19285ea166857a15a855a126848a11a83ea0da834a0ce829a096822a08281fa07a817a05a815a04a802a0027ef9fae7e19f827d79f527d39f467cb9f1e7c09ef67bb9ee67b79ece7b29ebe7ae9eb67ab9eaa7a59e927a39e7a79b else 0xa42a907a4068ffa3da8f5a3ce8f2a3c28efa3ba8eca3aa8e7a39a8e5a38a8dca3568d4a3428cca32e8caa3268c7a30a8c1a3028bfa2ee8baa2e28b4a2ce8b2a2c68ada2b28aba29e8a6a2968a3a28a8a1a28289ca26e898a25e890a23e88ba22a889a222886a20e882a1fe87ea1f687b))) else (if page < 52 then (if page < 50 then 0xa75a9d5a7529d2a73e9cea71e9c5a7129c3a7029bfa6fa9b5a6d29aca6ae9a8a67a995a63a98ca626986a616984a60297ea5ee977a5d6971a5ba95ea57695ba56a956a556952a546946a516943a50a941a4fe93ba4de934a4ce931a4c292da49e924a48e922a47e91ea472916a44e910 else (if page < 51 then 0xab36accab26ac7ab1aac3aaeeab2aac6aaeaab2aabaaaaaa8aa9aaa3aa8aaa0aa76a9aaa2aa80a9eea7aa9daa72a9c2a65a97aa59a946a4ea926a48a91aa43a90aa3fa8eea39a8aaa22a86aa19a842a0fa82aa08a81ea06a80ea01a7ee9f9a7de9f5a7be9eca79e9e4a78a9e1a7769d9 else 0xad9ab64ad66b57ad4ab4fad36b4cad2eb49ad22b46ad06b40acfeb3dace6b34acc6b2baca2b26ac8eb22ac7ab1cac3ab0dac2eb0aac26b08ac1ab02abf6afbabeaaf9abe2af7abceaf2abc6af0abb6aeaaba2ae5ab92ae3ab8aae1ab82adfab7aadcab6eadaab66ad7ab5aad1ab42ace)) else (if page < 54 then (if page < 53 then 0xaf32bcbaf26bc8af1ebc4af0ebc2af06bc0aefebbdaeeebbaaee6bb8aedebb6aed6bb3aecabb1aec2bafaebabacaeaebaaaea6ba8ae9eba5ae8eba2ae86ba0ae7eb9bae5eb95ae52b93ae4ab91ae3eb8dae32b89ae22b86ae16b81adfeb7eadf2b7aade6b78addab72adb2b6bada2b67 else 0xb242c8fb23ac8cb22ec8ab222c87b21ac84b20ac79b1dec72b1c2c64b186c60b17ac5ab166c58b15ac53b126c48b11ac45b10ec41b0fac3db0f2c39b0dec35b0cac2fb0bac2ab0a6c27b08ac20b06ec18b04ac11b03ac0cb026be7af9abe3af8abdfaf6ebd9af62bd6af4abcfaf3abcd) else (if page < 55 then 0xb57ad52b536d4bb52ad46b516d43b506d3cb4eed39b4d6d33b4c6d30b4b6d26b46ad19b462d17b44ed12b446d10b43ed0eb42ed08b416d04b40ad00b3f6cfcb3e2cf6b3bacebb37acd7b34acd0b322cc7b31acc3b306cbeb2e2cb6b2cacb1b2c2caab29aca4b27ec9eb25ac95b24ac91 else 0x2e51b8fee2fb7b2debb79ade5b78eddab766dd7b75add4b746dc8b71edc6b712dc3b702dbeb6f2db4b6cedb2b6c2dafb69eda6b686d9db66ad95b636d89b622d87b61ad83b60ad80b5fad7bb5ded76b5aad69b5a2d67b59ad5f))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3571 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 64, refAt (3008+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg48 : ∀ i : Fin 64, refAt (3072+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg49 : ∀ i : Fin 64, refAt (3136+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg50 : ∀ i : Fin 64, refAt (3200+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg51 : ∀ i : Fin 64, refAt (3264+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg52 : ∀ i : Fin 64, refAt (3328+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg53 : ∀ i : Fin 64, refAt (3392+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg54 : ∀ i : Fin 64, refAt (3456+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg55 : ∀ i : Fin 51, refAt (3520+i.val)<11858 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3571) : refAt i<11858 := by
  by_cases he0_28 : i<1792
  · by_cases he0_14 : i<896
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
      · by_cases he7_10 : i<640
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
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
    · by_cases he14_21 : i<1344
      · by_cases he14_17 : i<1088
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := inPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := inPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
        · by_cases he17_19 : i<1216
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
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
      · by_cases he21_24 : i<1536
        · by_cases he21_22 : i<1408
          · have h := inPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := inPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
        · by_cases he24_26 : i<1664
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
          · by_cases he26_27 : i<1728
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
  · by_cases he28_42 : i<2688
    · by_cases he28_35 : i<2240
      · by_cases he28_31 : i<1984
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · by_cases he29_30 : i<1920
            · have h := inPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := inPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := inPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := inPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_40 : i<2560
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
            · have h := inPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
    · by_cases he42_49 : i<3136
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := inPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := inPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := inPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
      · by_cases he49_52 : i<3328
        · by_cases he49_50 : i<3200
          · have h := inPg49 ⟨i-3136,by omega⟩
            rw [show 3136+(i-3136)=i by omega] at h
            exact h
          · by_cases he50_51 : i<3264
            · have h := inPg50 ⟨i-3200,by omega⟩
              rw [show 3200+(i-3200)=i by omega] at h
              exact h
            · have h := inPg51 ⟨i-3264,by omega⟩
              rw [show 3264+(i-3264)=i by omega] at h
              exact h
        · by_cases he52_54 : i<3456
          · by_cases he52_53 : i<3392
            · have h := inPg52 ⟨i-3328,by omega⟩
              rw [show 3328+(i-3328)=i by omega] at h
              exact h
            · have h := inPg53 ⟨i-3392,by omega⟩
              rw [show 3392+(i-3392)=i by omega] at h
              exact h
          · by_cases he54_55 : i<3520
            · have h := inPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := inPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6804, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3571) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6804, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 501533195005409225 191627875205580194 126455740789360866 500679986801608890) (.w4 361042178683123650 442666214974630478 164185615516252102 208799305125664054)) (.seq (.w4 381062076425123734 501519588268388902 150521945088440098 189226971410674070) (.w4 61719670061995046 349255262620684914 397800341722436206 208799305125663998))) (.seq (.seq (.w4 451708597652240278 496607532824991046 157702830459631563 98734634694417902) (.w4 101827431984598250 30612802621081826 336297294675261362 107314218265159366)) (.seq (.w4 180501474722647454 189092955508389834 208799305125663354 120546660732049210) (.w4 191627875448207298 502553541803967906 79877477779971565 203016234354675214)))) (.seq (.seq (.seq (.w4 116321937232696894 123510265382776850 425666016222843790 162763826581935046) (.w4 189092955508380218 456487045164373318 775707927948419 336333251811943766)) (.seq (.w4 271987430615623365 451712304393431630 492945192867534150 336307507965671282) (.w4 502236882455168418 332072197807716299 334477903310165454 58348425952167482))) (.seq (.seq (.w4 2613189402361862 191619023469347498 349255318200194370 401743125986225194) (.w4 349521567418877658 191334164217267734 502375973452625838 208789894546133674)) (.seq (.w4 501808656724698335 332072502572813834 162763637731307242 120546587403162162) (.seq (.w4 168538320002168770 169520188392411758 500679986873186250 501533083247646006) (.w4 83812401283184418 115202947054930802 252837288204247246 439736668348289246)))))) (.seq (.seq (.seq (.seq (.w4 149116138746884026 191619860837239762 121955418323228470 282684363501056686) (.w4 282708824253216054 494772581168519289 116601015829202554 489841997569266050)) (.seq (.w4 156296696827679394 160519731984273582 196545896271512958 168121063970247286) (.w4 400901788739503950 349526618244842886 61715061907728070 502508379913654966))) (.seq (.seq (.w4 397800350022308410 492938131941823742 208790444614170402 163045929062446998) (.w4 105603637360790882 116332670431858722 254532086476901618 209208821309050242)) (.seq (.w4 100137675867099698 159706746259311570 178118622684196793 116325068355221090) (.w4 189085825883114738 96760702036415814 489878384354726954 181345066365292025)))) (.seq (.seq (.seq (.w4 109284659179357858 349245143723872786 181484712880843930 191054999619179562) (.w4 166427927754255402 208799305129080506 50740913753241494 502506155074982450)) (.seq (.w4 36105944751519682 9501174223144622 784624014000142 24006408555790598) (.w4 351223156209691802 170508507436494446 165020247920939974 282683887683570242))) (.seq (.seq (.w4 90157456144668378 271983251634063622 92959505896517562 191056073668495546) (.w4 191619860862670142 499422132680069754 501533319294818102 120546587403945378)) (.seq (.w4 489887339651599038 295621140876174689 45669317161060370 346290583884337630) (.seq (.w4 414263616620668218 334475395043107350 81278655136212734 165015437537907970) (.w4 127450953795055546 161640203065821366 166427927754249538 163049381943908150))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96761930356691438 185143909463177162 166012127742333962 492945192747083462) (.w4 349521567407997078 191066089248327190 496607507202389874 456497348774659490)) (.seq (.w4 115197184410157207 106471769067296678 108156920935549726 180500263483672898) (.w4 189086646479688846 209212648483263814 96760702036424598 325575945113122762))) (.seq (.seq (.w4 501663993553554954 28926619937355702 349245044505772802 185005078530041910) (.w4 191619861054821686 499422132680069754 501533319295211310 120546587403162162)) (.seq (.w4 502237062466834906 501804708723406434 349240809670902582 397800341311924278) (.w4 208799219226317434 334146144329742230 81379246283474 28933303111458322)))) (.seq (.seq (.seq (.w4 177540584244184318 5284190766175342 299564728381148394 191056073410678262) (.w4 208799305129077802 163049382216152982 96761930356691438 489850282673518538)) (.seq (.w4 299604864856823110 58759385635690917 328833805115261686 195275204437945098) (.w4 108868747592411190 166434219883172370 208799305129080506 502504750975498134))) (.seq (.seq (.w4 191629039440040462 455780789297908939 165864613019849658 248192499914703670) (.w4 61725648953223222 101827432132187378 189092955508378398 496607270939727174)) (.seq (.w4 501533319294826354 161501243759986082 162637503125075906 170331061893805666) (.seq (.w4 63553324883326902 494632561171960402 271980970905897474 92959505896517562) (.w4 489846764734843066 120556994106821310 397800341406300098 496607270963188990)))))) (.seq (.seq (.seq (.seq (.w4 500679986602784626 235504330207737774 72693122799699114 205975102068827426) (.w4 499412807999886662 261012715648394950 48484174317563034 496593900877053966)) (.seq (.w4 502553691838940578 434960325462406773 191620367683360126 54829391617660214) (.w4 496593776371637498 97044998036489946 502083379974574766 291120878556876030))) (.seq (.seq (.w4 72414997752910798 325738529622538186 327849578999383678 205975102068827426) (.w4 48485901073725026 27092849278779406 261005246481367850 401746213933885134)) (.seq (.w4 191056150579185174 166427850639217982 500679986873185978 440871811364753970) (.seq (.w4 496607532824991046 84950040196055811 213148539039723454 325744452507211402) (.w4 58196968177217554 189656622543484634 174023581996361438 101686720227910422))))) (.seq (.seq (.seq (.w4 78605080641079782 63558298755467442 164185465177966278 209211355415123262) (.w4 492938810519654962 440871811054898198 496607532824991046 27097612410096962)) (.seq (.w4 500679986873177398 81962402296494 493777518709375714 444812130020557098) (.w4 495783109003106 192883131150698690 429887728570144094 195279040081635014))) (.seq (.seq (.w4 179513989022029530 492938823623578942 440871811054900362 496607532824991046) (.w4 208789894418469970 456497284639700886 48635816885519107 328833160894416518)) (.seq (.w4 195275204291013386 27093858468046534 191056988191797490 501533195005406250) (.seq (.w4 54123568350463394 633333779080910 191334623677319010 61996412418724474) (.w4 355715713667859931 331322686 0 0))))))))
def a0 : List (Nat × Nat) := [(2707,316946805163287318453867913230),(2389,82513909992074460306604063),(170,2535581004224629484413361812922396),(2084,8722025451597839893383138543493166),(2008,163817086352098117050007686),(1134,407092149369684040944522934002953561637534355409600558),(3568,58337349026720629911928863),(3570,170160459558560584586850712137424921944080),(3480,309519165554809387799546159118),(192,58334840197458014983544863),(374,2292184661340905854005515338907679),(2527,7140245066641150189667251090882591)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183004776173741949 54818005504033306 18969335273559406 85641985451170881) (.w4 86064030097673738 282674198224898274 174034160118205442 191056786334749734)) (.seq (.w4 209212648202638590 41871496895835287 160523361226000402 163748645677899942) (.w4 417358733651411358 370357725311862598 66498920730134386 211885814252934))) (.seq (.seq (.w4 52283991956717570 355715606037202378 52711264075978190 191338445987719186) (.w4 208799304821577026 195274092341966742 492945192747345606 501519588403128342)) (.seq (.w4 68751316738488098 41879678883275834 204708954210502674 306882992060312726) (.w4 196404145288322538 18931191645935058 387668436246267146 49610735654471522)))) (.seq (.seq (.seq (.w4 48063916358961178 634274360132878 58757903536029710 360923064910546562) (.w4 191338445990073670 208799304821577026 27107293251843990 397796403094689198)) (.seq (.w4 50746127712728762 52682020996855726 22172156924073686 62005521760331794) (.w4 496607533236825130 111407000178567187 488572598228684082 78745045033095390))) (.seq (.seq (.w4 81289018912354322 191619860846423190 145317102574965458 456487874093061158) (.w4 499278491506095679 306315540849951122 164180495746401246 181487268519548598)) (.seq (.w4 54962917855663918 191343299150283134 776137127166038 351221116290013114) (.seq (.w4 48767315745644138 41739349488107522 177542886783387162 169524062296675410) (.w4 208799304844776758 27107293146462102 62005521763734126 496607533236825130)))))) (.seq (.seq (.seq (.seq (.w4 205688747645014546 24042546193007979 494214750845601129 24001499333604926) (.w4 499412807875101518 27107293565490990 397796403094688366 488620530456803002)) (.seq (.w4 351210979864543965 2604320145614962 204426976824733906 166005827237259282) (.w4 191056988098078406 496607271155209534 501533319294826354 502270842762233250))) (.seq (.seq (.w4 181486302214689773 364311115498984586 166005827242504402 208796203878126138) (.w4 118855650134656418 78324297140996290 189086590589274286 181460890138645830)) (.seq (.w4 185004601906896834 494210348378562098 397800341675119906 208799305129080506) (.w4 502222554444281750 78745032163274826 191619860860579770 188667332830342175)))) (.seq (.seq (.seq (.w4 61721688840409810 490520242537567542 190493226649327358 195288347280217454) (.w4 361076936679821934 78745032163273758 191338390407688122 492938900738616362)) (.seq (.w4 50746127842752370 502222554439694254 68619800669041326 325739130921747626) (.w4 191338463196813862 54818760657835330 493049621751080978 179524176328077610))) (.seq (.seq (.w4 360926934779630630 67063412691637710 49752731560127050 492591946727530) (.w4 52148305406394390 351220609229456850 234833356610811710 494205478019733210)) (.seq (.w4 166427919166149178 336307507965671282 163903960448959906 493053689399935746) (.seq (.w4 179524176328077610 164175926058882086 493113976508847414 336716543567403625) (.w4 72552393901147058 302802700282562070 31034401096009586 351845886526046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 52148305406394390 497588108482643410 205694121013355622 191337625676879118) (.w4 499422132375983426 163890353992578966 19542408754692866 439749231153587481)) (.seq (.w4 349245143449548478 78745032163276350 19497917090836410 166427927754255402) (.w4 500688855978030778 456497370096547758 163608346012451371 457512593391945746))) (.seq (.seq (.w4 178108774174766073 149261123883176918 78885786829918558 439747495906445518) (.w4 191619860862283706 456488428143843126 173045506206767019 78324030889858190)) (.seq (.w4 164182695015025566 287223960282010934 104642710194686869 445515830258112018) (.w4 149116138748846050 298446735816460474 34556046489227798 68611636613154826)))) (.seq (.seq (.seq (.w4 196406941274935938 58204892562788998 163749452828447262 165297256002684178) (.w4 490540539298391354 334332622001614438 209080779798286834 163904084730779438)) (.seq (.w4 160807898598422466 60180319720116846 494200624533808010 345022851327656706) (.w4 349521567408002782 489842658817017366 401743125705601574 50748004334647074))) (.seq (.seq (.w4 456487054026932778 315045860845331743 143763351050200094 422425961502149534) (.w4 439747878473900322 160521308317746746 494061017310798 349250744148103790)) (.seq (.w4 61715061907732066 191338445990072818 496607270939733034 501533319294826354) (.seq (.w4 162778231898965410 191614685669439198 241162702828319406 210335219472735254) (.w4 425246634234163494 78605136528085338 177544063284752106 188664141667832658)))))) (.seq (.seq (.seq (.seq (.w4 501941186695992458 494204657507570138 191056150546954178 208790444614170298) (.w4 27141082073208634 488572593999907797 186131103312588730 349255262268102362)) (.seq (.w4 191619861054821686 500679986873185978 496607532824995158 286054117760008962) (.w4 185005186015761390 190362401028282158 191627364331493086 494061195957558))) (.seq (.seq (.w4 50751019395262158 498992724951274814 254247239998845282 286054458065361810) (.w4 27098338247381562 334475854732134086 78182065025387430 3731963729480482)) (.seq (.w4 439739318542467094 60166794916991598 496593900877053966 364304776254391714) (.seq (.w4 78745032163276738 500679462598160314 195279095970215794 248380413768578878) (.w4 168115364509195381 191055326029486994 499422132680069754 439735109301507886))))) (.seq (.seq (.seq (.w4 78898547234650006 191619861084702910 52859667055489710 421593468173620054) (.w4 248336982750204970 378379109182280250 432985069882376962 7811044518077730)) (.seq (.w4 165025423188230542 49762962272366802 189654432110544558 58204892287282774) (.w4 364305266118033410 497583349525723054 106623974071014718 189093934656325826))) (.seq (.seq (.w4 492948294122280262 456497198319867190 72698100666768275 254243885538029146) (.w4 164176128157097034 61021248686723706 14003618465522978 49762962444845078)) (.seq (.w4 54827918266140334 189649604614108962 501523999360620246 184303319637599999) (.seq (.w4 58207688463820542 364305266118033410 191056073680029206 496607270963057982) (.w4 50751169862514546 231310082 0 0))))))))
def a1 : List (Nat × Nat) := [(2853,2810217878225856615698452526028153920325648400),(170,309519165554764341359052955679),(3471,71451116453204609986446854177465679888),(192,7120952172541261594655),(3535,34156065550748399555690527),(3568,71451116453204610392108580166697320464),(2588,309519165739321864532915380230),(2495,11419241679408367887336107446382292868075446591504),(1764,2636073435097917022784199455074759040992382187682492833808)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 439739318397246353 106623832440649622 189093934656325826 173149875017815366) (.w4 186271522762464822 160805004106339446 78745032174672786 189086646423859410)) (.seq (.w4 500679986867148102 496607532824995158 456497228491981570 83822057536789395) (.w4 422426064662367670 186271578590089746 501947912571393142 191056150671469874))) (.seq (.seq (.w4 500679986867147386 496607532824995158 248346483214451458 423413447542749115) (.w4 107455557391294402 186271213523112974 422191211615164206 107456321645915905)) (.seq (.w4 7860045897080770 497579063297123369 52424725204250198 160385686374130790) (.w4 189227392293343802 50751019522661266 7786465546811310 421620702717872394)))) (.seq (.seq (.seq (.w4 181486164698010606 492938883775801086 27107246049015666 501947831152480878) (.w4 185010146705586107 208799304844523450 184275875729061782 397800341426743850)) (.seq (.w4 500679986873185978 225263562832970498 98732246916341850 79733351586925814) (.w4 68614746573965330 353628583167454 222164332663997906 176838490393620166))) (.seq (.seq (.w4 28926619771414642 178814944203444754 489847486507586234 54828842057803830) (.w4 191338445990069978 492938132133844290 27107246049015666 50741712560663118)) (.seq (.w4 501950970772666286 74954460685644462 380062478550370134 501953706531427498) (.seq (.w4 397800341432898034 501533319294826354 252418364853289730 63543639902200962) (.w4 191056988450915114 500679986873176698 349246036646102434 492945193157068514)))))) (.seq (.seq (.seq (.seq (.w4 256319021934262190 78746810321930434 174037093903577298 181492555568975286) (.w4 191056786352575658 499412056406168830 27097015708751662 501942144477631086)) (.seq (.w4 496607533236825130 496850083964715818 58348425037841562 500120592739794950) (.w4 364310609106899442 401737168590411182 50747428773892730 397809828894942918))) (.seq (.seq (.w4 500161004501939898 376134159789399949 83393346415430146 78605136482471350) (.w4 323744145813741410 417370441470775518 500115657809138750 282673644246471106)) (.seq (.w4 168679392545672630 60180439825585326 166281933073614490 65799674219003918) (.seq (.w4 326019124406331086 378937360660638278 349245143449535274 378373564691973858) (.w4 191338445991249314 166427927754255402 208799305129080506 501989367784880022))))) (.seq (.seq (.seq (.w4 349280847369409485 349241333669762029 272119539463038663 123501782601370122) (.w4 172476912510862123 191056150683780250 429885061289021994 203020014031410430)) (.seq (.w4 115488082283768339 295624847651705970 59744401731820950 48072978393137438) (.w4 70375187096754 6544497225962926 407084742403498066 169664464646910502))) (.seq (.seq (.w4 478726871176123634 496598071143240178 501524424417818482 118855650134659626) (.w4 149256687056783554 127305762042480850 165025315886139570 422860827064740906)) (.seq (.w4 282967999879001122 191056150676715450 188659868175473095 396253758166048979) (.seq (.w4 151930553348326186 469574794084557010 209080780102380050 501948887445870382) (.w4 118858639487079034 149254509508497758 439736676883697210 79307999328153978))))))) (.seq (.seq (.seq (.seq (.seq (.w4 202738199749930938 456497323229910666 245664645519550995 70300576756729110) (.w4 70392692156538 6544514581210470 407084742403489854 210065310858162726)) (.seq (.w4 90427966004466630 136449631416299250 181064321593447210 347703155924216338) (.w4 191337548598547026 499422132680076330 282968025920640814 191056150676715450))) (.seq (.seq (.w4 78888136204814934 191619861084702910 85016009355950 46101004325291434) (.w4 501533194916791294 501948887291859506 310578282999124602 293513162724159713)) (.seq (.w4 316594484345115682 61714645315556354 181627267243643098 501533280908153882) (.w4 191056219708661610 78745032193805618 447199543611043770 209071910714283262)))) (.seq (.seq (.seq (.w4 166009679520806806 102814579005664298 440271710975371794 310587607398691366) (.w4 168259027048931533 169108979435777022 161366858769441402 123501778420436250)) (.seq (.w4 282968025649189362 163613160786180026 91413716819053526 149254509508497758) (.w4 78605797888035026 78324297333278902 200767093453162670 189094463052392782))) (.seq (.seq (.w4 164176660534859078 456497322961865578 131803615388667935 492801792479508151) (.w4 145176468214460146 500679986867151654 166437398244571054 78885993068565050)) (.seq (.w4 191619861084702910 480381895084413550 118296273599279130 209209426913728890) (.seq (.w4 178074522884051162 143629021569287322 316597280404873426 144047879848793718) (.w4 106612274661231678 78745045022345426 492938900738617274 163904084730394482)))))) (.seq (.seq (.seq (.seq (.w4 164175359432793962 178079672567141686 417331500117329050 191056404321208582) (.w4 145317828489319678 417394686822092787 501241738220220641 30048718793813590)) (.seq (.w4 316593414724063218 191056150846972114 163895176928761086 191619865169695274) (.w4 78324473506598899 209068032638004718 329795746143868718 440297432433229826))) (.seq (.seq (.w4 174175675297104746 208799218928924574 164175359228852118 205694077861827894) (.w4 501946099993487542 501005317474039726 445509649881837793 413700237247842618)) (.seq (.w4 422438859628426894 204432392527089650 191338463369958658 208799305129080506) (.seq (.w4 501948887718115222 163613160784073338 480835020576633518 414685399643917214) (.w4 330527057316622710 465350062582595774 501533194724643510 422861024627328730))))) (.seq (.seq (.seq (.w4 164175359432793962 500679986585998294 465397620537104050 54549978147139289) (.w4 497016933696868946 191622145783183226 501533195005400382 184722963700719466)) (.seq (.w4 61718669474215866 191056593368454282 170905746056877870 266499776559389822) (.w4 203020851564324878 48075469474169118 211121668161954 6971571769376770))) (.seq (.seq (.w4 407096621879066814 492801019384377894 78885752452746786 499701571456534702) (.w4 41175695094256598 184723461923079322 191337548541924490 191619861054821698)) (.seq (.w4 500679986873186082 166437398244571054 456487036557922874 207101122279156243) (.seq (.w4 499842463956276998 191338463167590642 282968025824826690 191056150676715450) (.w4 202738547703854975 145173122675968194 135245754 0))))))))
def a2 : List (Nat × Nat) := [(55,5172593867438372551640882986754188),(2995,347126898377155771949400880604706821849134),(3530,18481994567480717189895961112928649552628919518968703866896391),(3566,508960089374670879),(2481,76169706144093617586184253),(202,40376826419320023299462888170809559005658574463034),(2100,628949709663081219180554887229),(2206,356560887379650179633292501009),(3501,120900883928637428513087633),(2249,623982232511053986381506781230),(2965,2843668996023551130947490980952006349535887406),(2939,296760621867526355961651519288463236096028),(3559,47153235668772122051993628),(2692,34154995477452091650465820),(3551,508949092983234591),(1031,859447863437275707277636246615187884502300836446585894494260416577567)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 163613177987141661 102260828588806638 181486637007180782 501948887603938462) (.w4 500679986560963194 456497297521972534 421583104450007071 339956576533154798)) (.seq (.w4 102250215725140302 179515101065973554 185005173137544230 191625654633956502) (.w4 500679986873185978 166437398244571054 378986125523096122 193168085119867093))) (.seq (.seq (.w4 307166335518184558 208799305129071086 321526356499838870 499835033656044586) (.w4 501948887575495902 73259693259952762 15003787509040990 501528418597928970)) (.seq (.w4 120132070502278574 422428581844430319 191066394485004078 307166395361693727) (.w4 14990778505564190 340102497979531274 191619860838953382 208799305129080506)))) (.seq (.seq (.seq (.w4 166437398244571054 500676172655039034 162212894078703831 442558157185551050) (.w4 169663064549296394 209212648218891498 191056150676709226 161498825692092078)) (.seq (.w4 456495639272426398 357263258956508927 492099505166553762 421593485510782262) (.w4 46948869615979958 100150049858584582 78885761061687646 189085748778184670))) (.seq (.seq (.w4 499422132680070470 501948887445870390 422428530191176314 83815005199210286) (.w4 339956331805620118 423317111480072110 67063623289481105 55244585996191034)) (.seq (.w4 169533322077470722 61011301125926650 499135860071151258 339964320390122010) (.seq (.w4 496607270963057982 501533319294826354 164175359432793962 205699403896263990) (.w4 145142362999034378 83816001507627602 501533319559451966 165019134490032058)))))) (.seq (.seq (.seq (.seq (.w4 83120792448870582 181491022509445802 496607468706141502 164175359432793962) (.w4 191066394227054382 36532254294390678 119842938920702978 165028352767637142)) (.seq (.w4 162487278080299578 83111317486382822 244396181933099274 491963032617423230) (.w4 339399764119852562 162487707868010294 20914560312872754 168114952380284934))) (.seq (.seq (.w4 191338154085526834 282967875595610642 501945777847603834 500679986586007422) (.w4 119847284355609262 163332497476228098 81245809880778 307165072403934982)) (.seq (.w4 222450845372847462 442845520420471090 60026559700865518 216236584797494) (.w4 328983910229683506 191339442438604506 208799305129071938 501948887718115222)))) (.seq (.seq (.seq (.w4 499835020464951930 205694077861833234 72521819224479450 211559816824334) (.w4 66926209169859614 180358465367512066 177659289774928058 423844559347332742)) (.seq (.w4 32310130803806738 470420936797258650 104921225664856446 78324503320793086) (.w4 161506273107445934 117740187303876234 119840391622626398 136458388911230234))) (.seq (.seq (.w4 55241674385862866 156439959811065054 242425415570230154 163759254094031030) (.w4 488585436135760826 397809816142809110 502231655013094670 407098438795463638)) (.seq (.w4 205701456425189562 282958559538124098 500678625058437050 496598058538973042) (.seq (.w4 78745032174676498 191619860892692410 286054078776062638 118012041284755538) (.w4 478581993531837274 43841937538756818 242425389756256814 335599727525299746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 226351542773942 407098512113607710 106612274625843550 72776079443990) (.w4 223715357133965502 189092955508774206 499422132680070470 282968025920640814)) (.seq (.w4 191056150676715450 189650008646694782 456487002211948246 184866149329967319) (.w4 105630844607859474 321801358960690398 72842261086275598 78742627035973826))) (.seq (.seq (.w4 191486472300605650 501523887528291370 205834853990995638 185144342922462938) (.w4 211744207222458 168536421590705182 191338261459709234 282967875595610642)) (.seq (.w4 180500839050065850 500679986873571542 362584776317015350 163762273466918554) (.w4 422437076921682626 501524424593580986 492938703129351898 212577272660110)))) (.seq (.seq (.seq (.w4 83392599117866014 328704827403733998 499418541806523530 166437398244570914) (.w4 499836016912568890 456487874364905262 479285521920205755 106471172041672914)) (.seq (.w4 55241128820780775 465492469380257086 321801333133878594 83390241451476494) (.w4 407083191667196326 180505860014805026 223707883647734914 499422132680070462))) (.seq (.seq (.w4 282968025920640814 191056150676715450 289679763684538238 133775791230357642) (.w4 244391789015012090 183315563188130718 163749405661407122 497451871827985718)) (.seq (.w4 145315633610555398 184723461928330270 492938892144874638 501948887718115106) (.seq (.w4 378950941125972602 271981473531762350 191066419982964950 131105789211031410) (.w4 156572854608278838 113649113635459418 431152072414409722 499972987701112778)))))) (.seq (.seq (.seq (.seq (.w4 105487714752465106 289007578674433682 78464773009387450 209080779821749502) (.w4 166437398244562746 378950941151007290 136870976394692930 498752405551910542)) (.seq (.w4 289750762396259405 289713503555228593 172333146844733483 12711380018467726) (.w4 244403690364272726 112667152069108666 113236441651287686 397800341385317134))) (.seq (.seq (.w4 20905356335191770 325314710840739162 117695181437211162 219623258052169010) (.w4 129554903542870022 79448732515119034 189084034789215378 209212648218891590)) (.seq (.w4 357264659253890722 131101147373703202 79448731422798510 113648668015931322) (.seq (.w4 209212648202638590 145322359579026242 110553297992617398 65935515811482783) (.w4 166003825626919306 492945192867927358 164175359432793962 271981477827917694))))) (.seq (.seq (.seq (.w4 191066419982964950 325314710837475186 219669966029928226 97185302423607561) (.w4 133641586399850870 113647946758960122 289711493680794770 357274958621643298)) (.seq (.w4 191619860834886466 282968025649190710 499834200128305082 325314710819504722) (.w4 131100739589715746 139263243071719874 498705688848178110 208790891078947798))) (.seq (.seq (.w4 145314001960113462 456497322949414706 468170614715616903 103234094181716190) (.w4 100139273604509722 136871208652048570 191619860819676598 271990450017867574)) (.seq (.w4 499412808041437398 456497322904327126 300864858104182623 67063636174374921) (.seq (.w4 500923898852873534 112956933769599158 78325448391985922 52156857021965414) (.w4 291118868481638402 209071382420325390 7626979874518 0))))))))
def a3 : List (Nat × Nat) := [(2692,508949093184651295),(2939,36225661849062973126247783307767013404),(3549,517271070998151636235915816379221117493255),(3001,15902241933151564062865),(387,311998672373972525687213645831),(1589,6383082398596487962631),(1269,129966388306317149217218567),(931,18853720984945092321425),(3543,4795007343086430494834704532464513508343799815),(2137,1064700371771600645366932971662),(929,702384678603142160360028496313001101959209),(1775,1302849454900107752932019627304965260160495602948270755617195562522707335564406118178277812703658070604242951)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328989119975332797 184165880669738302 223707720294539494 325314710819518382) (.w4 501948887603951394 191066183718212218 249928526139692846 166294959755441997)) (.seq (.w4 398507378921900914 296328401929572866 83402181234459478 208799107276412222) (.w4 501948887718115222 205693669802316410 46941405035828954 496602155478878042))) (.seq (.seq (.w4 105462783865727506 123501580681546062 65941507233848255 72843760349415438) (.w4 166437398244571054 223710537956790842 499412808313280302 496602155478878042)) (.seq (.w4 110141744804768274 421441555021629618 123509255692169610 167975369963147298) (.w4 500679986867148098 223708519322030642 191342646694319062 282967875595610642)))) (.seq (.seq (.seq (.w4 191056150676715450 498859314785268398 396809350980908098 480422635884446550) (.w4 500679986586391870 166437398244571054 205834853992305210 501356780263512278)) (.seq (.w4 165023654127536834 71960445133926 178107313778535438 407097846107280042) (.w4 191479192221852798 500679986873186082 166437398244561458 378950941151007290))) (.seq (.seq (.w4 178673068509304534 37517417025090222 282967875500976022 191056150676715450) (.w4 300802079516076562 6556716559305026 99720136629747714 43845343624500150)) (.seq (.w4 179515100978951994 480413174073603850 492938896445739990 282957722294892322) (.seq (.w4 499834200128305082 271981477827914258 191066419982964950 169497782721656690) (.w4 181486469734147342 191056150697022706 165024709612508974 75434706677766)))))) (.seq (.seq (.seq (.seq (.w4 209071378329450370 164175359228843834 208792364191001106 429885911692547382) (.w4 497442500365977782 479284778695724690 223716898710816954 499422257242519422)) (.seq (.w4 178071370668127930 423132728548470502 78474268835251030 189095476575406266) (.w4 500679986867148102 164175359432793962 480449428189025590 305202719070173085))) (.seq (.seq (.w4 106340063869735634 188242036586388414 356418812564279842 495758684196637458) (.w4 499834728406914290 30058975289611374 271981039729054702 496603792040990934)) (.seq (.w4 208789074209480554 54551017607083926 492948358547977558 83399853475009619) (.w4 177545927588385490 377537355898885230 495753281097761622 185005173137544230)))) (.seq (.seq (.seq (.w4 480413307227932174 191479192123809330 208799305129080506 282957722294892438) (.w4 191056150676715450 223751353192232830 370785761654156293 222579303695987090)) (.seq (.w4 182893608228293762 37514333899658374 78887616540906806 79168911081539774) (.w4 78324297333278918 191619861084702894 182937481368375866 370785761654156293))) (.seq (.seq (.w4 112667152106336658 170227375997783110 176701330471453718 357271806190621774) (.w4 156433972571346230 112944860282947778 285206931849940690 429885044108627490)) (.seq (.w4 162486440564036862 295448755238801954 439738919219436230 182893960716159862) (.seq (.w4 191055317420809318 106615032092497718 78745032209665674 79307999290658962) (.w4 145317304500957114 470528415545887042 413144589067690490 83394768125629546))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106614478110790106 112944860282947778 79449823452139430 78324297333278926) (.w4 191619861084702894 145316415419520814 451702035200384103 184732279487279314)) (.seq (.w4 501533319294826274 164175359432793962 191620917422527798 222394917565102) (.w4 407084741999667694 62006428282459458 166437398244557654 434949287396971066))) (.seq (.seq (.w4 24253322942945494 162482020888028070 167556091197686311 496242676007306) (.w4 168252258043765218 357267283218203670 255804711076696754 492938896445739042)) (.seq (.w4 78335666312386350 78745032209664174 296328552196943802 501523041286689326) (.w4 30062729146995234 191620917651374154 282964285000320738 191056150676715450)))) (.seq (.seq (.seq (.w4 505179660331282 10489978744548470 160938633301663638 110552735431726670) (.w4 177694413012410450 191479192075706722 78885993043269430 133492954508626110)) (.seq (.w4 127305762042218698 189234672144156850 356422673720743166 501527082979366030) (.w4 2604560863016850 62000711426846794 164175359228852002 83402280026836642))) (.seq (.seq (.w4 369943531503162070 456497323021112630 110552340193909851 37377144290612154) (.w4 184162796881249298 492937985972704398 115068176271087414 78604569527388370)) (.seq (.w4 189086590589274294 163890216239046886 500543754492524462 223715511339647830) (.seq (.w4 378950842246567238 164175359432793962 148974111659627830 371622837876755526) (.w4 189085735524566062 191056644595062086 13871325122308419 495955113349598)))))) (.seq (.seq (.seq (.seq (.w4 36803443930771138 439738919126766626 97186118582867594 136871230008529646) (.w4 180501371627574278 163337144796124186 46243142205379118 61995780598478738)) (.seq (.w4 496607270963057138 282957722294884150 499835020467058618 78888136484399634) (.w4 79449823417534654 78463548579186894 78182065049247658 189087642632138682))) (.seq (.seq (.w4 164185559707096390 115343684736234158 133775558007295310 115375090291380362) (.w4 305227565485591841 72409865152432173 260858620443566882 151929724454898186)) (.seq (.w4 118857819279667410 189093934656325826 208789602503562566 73644497905849654) (.seq (.w4 316450452340671818 164178240939819306 290669388399055910 47231212088262670) (.w4 478729443977401002 501533194890850034 378940697631072106 78745032150691914))))) (.seq (.seq (.seq (.w4 189087642632138682 180511146985198918 181482875043517382 499412808313280302) (.w4 478723696176117630 290693357361894186 78745032150691914 189087642632138682)) (.seq (.w4 180511146985198918 208799339491824582 420708409572800406 161499216488773518) (.w4 78605493111695686 91412625873373366 189093934656325826 180499589218374982))) (.seq (.seq (.w4 200916184430483246 118198236976977482 120127407035459857 151789807299792158) (.w4 36804895732609234 282968025916838386 156442992256291450 181062955698161858)) (.seq (.w4 499412515846698938 180229397131103662 500538312775634254 429885044108629002) (.seq (.w4 191619860892685570 499844469434552890 115308060088931638 150105402754796774) (.w4 78182065049247658 290735293596774330 0 0))))))))
def a4 : List (Nat × Nat) := [(1775,1064705510444221784887615643694),(2533,299615645646309668781402955807),(1589,508949092983103495),(137,87399195161845534525026093837603676172),(2640,2685236016160461326250211358380368726780625967939078963225),(3556,508949092983218207),(851,1337036905024550946210565169305),(2168,8965456465265476383211903495020602),(2628,1544905178856048592026940344914768327377389979432558624779),(2065,12806666938844801885357364839816626927290825258806107286208516)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 164176127940567109 492938596087305242 208799317729415918 634763151128470) (.w4 407084123524767974 501948887718115106 378941517967725178 10485353346534631)) (.seq (.w4 378802910630314054 202323559289795878 168114952167823626 290698786239352038) (.w4 166430715479003886 78182065335767610 429885061289019990 191619860892685570))) (.seq (.seq (.w4 178118532374139914 501945777822185362 492948306718823466 290742397762737966) (.w4 168113887001917337 423695712855067878 164175359228842482 429885061289019990)) (.seq (.w4 191619860892685570 178108800276698138 500679986874234750 500792099283866934) (.w4 500854465249741086 181355245391516673 166845222649009042 73677507593185170)))) (.seq (.seq (.seq (.w4 14003794556420102 2463226316007698 501533194789258786 78182065335773714) (.w4 178105694621339998 61718914246719378 123227012381348902 290708325490037770)) (.seq (.w4 78604569848123934 79307999304419510 189087642632138682 501948887716533574) (.w4 208789894546133626 181521108842518326 47370588025061577 422861067447505578))) (.seq (.seq (.w4 163188878337971238 181627164274405130 492937985903105034 500679986602784546) (.w4 501948887403673518 499835020464951930 78745032150690322 87892981765967046)) (.seq (.w4 189234672144419002 500538725109799126 177691810376356875 135322365722830738) (.seq (.w4 67203591804886582 440730115698918958 211121447842002 6978031372932526) (.w4 51030776336023742 191479192336149810 208799305129080506 434960772428674966)))))) (.seq (.seq (.seq (.seq (.w4 429885061289020722 191619860892685570 282965624718047122 191056150676715450) (.w4 456485709403196250 169392692187541743 356562861416976178 492947963402064598)) (.seq (.w4 500679986873186082 78888136178612094 223708012724684990 180511104045356286) (.w4 166437398244568818 356397532082541114 47228961644939170 122938373266802714))) (.seq (.seq (.w4 497655896024242 178530982376833030 6685243649496494 51030776442204398) (.w4 191488379271195954 208799305129080506 156441282973480854 189234672144681154)) (.seq (.w4 500538725109799126 501948887644836874 492411117954208378 377956166481815441) (.w4 123930261339309374 211121447838898 6978031400195162 51030776442192062)))) (.seq (.seq (.seq (.w4 145315634003258674 492375748918055606 496607270963064562 501533319294826354) (.w4 164175359432793962 78888136432227638 223708012724684990 492410795857220862)) (.seq (.w4 377957167209194849 165157132715632530 60307454875468074 72974086434391914) (.w4 196412584984258258 70375187349518 377674116097312454 6544497226219718))) (.seq (.seq (.w4 407084742403489854 191479192066011686 500688855978028074 166437398244571054) (.w4 189233117471117882 456487891286831178 123504243621539123 385561080474833622)) (.seq (.w4 46942650435446674 168394434257815418 70383777284102 13863069964895454) (.seq (.w4 10494600336179582 167551100232204358 502236637331395254 191479192066010418) (.w4 499422132680076330 282968025920640814 191056150676715450 106621921378514814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189234672144681154 500538725109799126 23160801352848394 160656908871607878) (.w4 316451470651097470 145315225562972458 169664185591728986 162763844201026214)) (.seq (.w4 499422020967273138 282968025920640814 191056150676715450 106611849732372350) (.w4 79450600774764738 223708012724685006 180511104045356286 407088344812729006))) (.seq (.seq (.w4 208797677267793578 166437398244571030 179207621198942778 208789701295153090) (.w4 176143848143369899 439747753808040318 164173237461522038 83389347777812270)) (.seq (.w4 499422231154996798 446082495412768418 78886616127050762 223708012724684990) (.w4 492948371143857406 225580940654220598 72420315090981773 73678130339586882)))) (.seq (.seq (.seq (.w4 43839751245206482 316455443092668802 172475477756412202 496598071142979850) (.w4 501948887718106926 434960772114485882 191066415961278786 106622260477769278)) (.seq (.w4 189234672144681154 499835037668022486 500678049836906354 351638006123566090) (.w4 46938995418277778 105629079274194810 163749405584457734 316455443092668802))) (.seq (.seq (.w4 173038427709833514 225540554710529718 496598071142977570 166430715479004974) (.w4 86214985566982714 160807490892663106 446082495750420350 78886616127050762)) (.seq (.w4 223708012724684990 500688933003400446 177652778613290682 99714720592373514) (.seq (.w4 184157251991045430 43839751245204426 235946826589606446 55239539351167778) (.w4 102249064956636162 191339498276590578 501524411800687938 378940697631072106)))))) (.seq (.seq (.seq (.seq (.w4 93100479312244810 83389347777809954 499834097349113794 180509442173122418) (.w4 78745032163276690 189087642632138682 492948332778165574 399347873197167926)) (.seq (.w4 177696062322054258 164175930363292674 131803202807338294 439738919247451279) (.w4 208787833075342942 456487010687848922 170937866747950931 173042134544359354))) (.seq (.seq (.w4 185144600612648786 499411944586948338 446070014568894114 127301613496374282) (.w4 93101102106743134 78322836876495250 78745010663000258 499836016920702906)) (.seq (.w4 500679986875539306 191619860862276154 354708935906497146 171915877932674182) (.w4 189086646435524818 15848247248622918 171745747129543766 492238323067722270)))) (.seq (.seq (.seq (.w4 354735013569697578 496598058232786006 15838815443027154 421696887994385518) (.w4 492238323067722534 164176454336583466 13418048004363574 165024362683369554)) (.seq (.w4 419481585682289774 39899153482584822 496597998128267714 434949549252481498) (.w4 399391738773050694 478438506855859509 439739593246966898 191479192093405470))) (.seq (.seq (.w4 163903960160343294 478486207228740818 173892408977201957 246088455737250642) (.w4 202315205619037862 492525875065861406 300694365174174514 496604367564771898)) (.seq (.w4 162767339914334734 422849806466745554 300726676246303326 177545377782901277) (.seq (.w4 105908089283096786 191619860836331466 2467340751411002 401080588344955682) (.w4 61724948618092169 177413023862559314 123930261526098066 164467610))))))))
def a5 : List (Nat × Nat) := [(3558,1020130602086300984172321317002),(3498,71450548545750518261633455219196510252),(1315,1523413899929245372002299104793215202216043519261923322741923667836959),(3557,62127574827039),(2136,13252876399736404683919852434262668384748959662751934518234036241260863494),(2849,97258913452676526014820447551526784207917854432118694899281781591910914449419),(1254,47453506572269801129727626201375815035390749974000296186507553457110725395360026902507911794371745659058257055524484717567155983295638011916)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 39899153484157849 300698488131355074 166427910803358014 209070446414476986) (.w4 145314001646458682 131815937231360530 165449821913026354 479283915426566010)) (.seq (.w4 79450600823398422 79026515754944718 456487891254587322 497647446696291) (.w4 15142699803415910 366410495615899806 161637488569812078 43432670408813610))) (.seq (.seq (.w4 13446668768458646 191479634712657922 221781028180530902 367262689996382253) (.w4 221746943600693734 70594238940466 204286741634167178 191056988320372406)) (.seq (.w4 162637322765014334 165449822257218770 78335527795929774 381477868216727186) (.w4 129554881907199590 78604329397853734 164174276902729014 83391924840240438)))) (.seq (.seq (.seq (.w4 131801574971871266 366658887804718898 492938892313835186 166010498974201750) (.w4 366415087246454790 189083219039950082 209212657073198406 165449822257218770)) (.seq (.w4 129702791074001582 79591110956879458 79450192752480154 209069436753743394) (.w4 83355676660143930 130965052748925330 191619861025589442 39629150261127343))) (.seq (.seq (.w4 184582788861330642 102399642175479742 82124033396252490 397800341407342146) (.w4 162767906950812926 422847332127277934 413286738356318894 399201905275110970)) (.seq (.w4 205834849552105506 349536750302724110 191056988081160418 30892817514829118) (.seq (.w4 35818242736980834 78431852769252714 371348982084997414 137578048402426358) (.w4 179094834268539542 191619861054821686 306610609647557127 187678803077309162)))))) (.seq (.seq (.seq (.seq (.w4 61719275114798134 29215168736727666 104924764964717398 422846335817026186) (.w4 174696295172604922 422708832488599286 191619865074666430 422748951734064438)) (.seq (.w4 289437530590095093 175716095040750794 50740866219709750 286723992641667586) (.w4 371377427917377350 95360980755487041 371376895171695162 371341212826671053))) (.seq (.seq (.w4 429885052698823106 234406604136460014 104922428324777666 191619861054821686) (.w4 30892769928352378 285769018595279702 422846335817028114 200906197646029486)) (.seq (.w4 174459288880359722 397799860412813806 497204292891644774 39769539636833797) (.seq (.w4 422991853566900018 204568186545968858 432002424434133254 113086465405562810) (.w4 189085825758071894 35822610823451974 43141136176449706 111161362332980078))))) (.seq (.seq (.seq (.w4 52848956453891557 315886733907263502 162203346279669690 78040030517859646) (.w4 191056481251034530 337706628189031511 67626392741943390 494194001773910)) (.seq (.w4 46796656171876354 174304309390287250 191056481274367062 35822791430575422) (.w4 111147983379171498 79449462628495385 429895279016620154 45952037798751830))) (.seq (.seq (.w4 30052811784791962 120415994638176618 111117235776069570 191619860862538378) (.w4 35822670952469042 209066090902390954 191063280330676026 221033079222958)) (.seq (.w4 296322861232759482 174445033830556722 111118790602858434 175289093722543430) (.seq (.w4 414791954683604010 442131065491884210 189085825831084286 297216321888261446) (.w4 361062720190622245 193584628157198410 350928929361958614 61722371611493694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 397800341432898434 166013367692264874 498858627503362 397800341298422138) (.w4 51022439980930302 154463642589967022 494484114071959274 163612520844570226)) (.seq (.w4 315886703543649278 136868524027744818 166990860722180982 335981396399821170) (.w4 347410496627869382 22734930536243578 167131610903152042 43141870969492342))) (.seq (.seq (.w4 269303591441040007 121541912023217862 164175350433125214 191063280330676022) (.w4 175540659694408330 174588636356215854 347423235483443986 96628361214886534)) (.seq (.w4 202743706069966486 154604385269128450 136027577976819506 494768466718174962) (.w4 418347958872643382 267618164896240502 356250176296785222 412996549880516946)))) (.seq (.seq (.seq (.w4 166004293641380682 140258108187553890 418350591608164046 209212656769765946) (.w4 397799860345577882 267617129594164534 131808806728086190 83809382878357282)) (.seq (.w4 347834512961503242 129694021659469250 432569789783020142 189085825758072526) (.w4 302662353371731270 191063280330673970 131809829076578990 175293552074632174))) (.seq (.seq (.w4 300585019407805482 46655256988419389 170081922578973370 161780691764580910) (.w4 442421753348171662 191619860862670142 163900945078095666 156433422878971186)) (.seq (.w4 139409654121301418 120406262482667714 157142642469704234 191054849309089206) (.seq (.w4 73113328548557486 160798862088022810 145043439318040658 300556754226327838) (.w4 174457317471883130 163611004670776174 397799860396561662 267621570828636530)))))) (.seq (.seq (.seq (.seq (.w4 174985084478625078 25267707305604878 194293168588662890 344605926095651006) (.w4 191337625921592854 163900945078097218 157138501905359258 51022246680269434)) (.seq (.w4 432521575633715282 189094317224702374 191063280330675526 297145525018762678) (.w4 267061459577538874 191063280330674746 367227442415738294 7531089871443922))) (.seq (.seq (.w4 77757468759490574 170081458695110854 161780691593272982 261284488112318846) (.w4 93102566698459994 494777696394480550 2890442236442342 205695989081507242)) (.seq (.w4 422851610298750210 209071378112779590 191060377140007798 136027577981932014) (.seq (.w4 78888079348833718 494496264753454566 209070549144375270 425499703257928330) (.w4 246084104871416102 376270001258575638 166989206984004154 456486061557092722))))) (.seq (.seq (.seq (.w4 393155111103929171 174445029726163538 429890808031557350 175438245113826974) (.w4 189085825831081266 267616511245227334 190951418114675574 341924285639365473)) (.seq (.w4 161789848598294002 165028352721366314 144612697887547802 293802626066353822) (.w4 397799860371004854 456487891254580534 161777942782716839 167700719661548346))) (.seq (.seq (.w4 83111515252921186 378247137640122702 376270001258575638 204427479122520998) (.w4 429890713568751094 293793920143266182 191479192068363130 302662349060510974)) (.seq (.w4 397799860467339058 191056966729142766 413703187012235950 174586076301036382) (.seq (.w4 191343634512553086 77480916185060214 341223364176975538 175715764469437698) (.w4 234966594043483446 174871648713910186 174733205059603430 162764586))))))))
def a6 : List (Nat × Nat) := [(1575,34396938788538474411262887662048223239),(907,249053276889222),(2603,39280700154569356641325371070392641405160960360479),(1665,37819198483206062686473347925925211533678760787998),(1370,225455719146298520654505615055614435811023764744053414939739955225),(789,176904546658655267019342420650165101335009091312329572748705906713),(2111,42374274372409806780139901900028641357),(2758,2292102947625947150233712409583623),(1748,5172640919437137009038756751999053),(1356,631425891973043850036904566814),(2087,631409872156402925670098378782),(2565,23021081841440509773980475626991800102972266102801),(1241,19166181037861177630828259600935026382064312659540470990891489918579691710071551099174781308404887799590654558225)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161364449195922277 52144878271015450 104641155241672706 78322635116581210) (.w4 378093012727433402 224264279758190 166002034528295110 342776862696481822)) (.seq (.w4 102399147997856882 209070639403700258 161501269504628538 175301175450339482) (.w4 51022246720515114 191619865297097566 170086191905968698 293802411507253754))) (.seq (.seq (.w4 191059307604546866 102680622123430574 174597273365720559 302668108596456950) (.w4 341223364279868854 164176127940698270 414020336965194626 370784292774947845)) (.seq (.w4 78322811132907382 406947788828913386 209912521719092066 361067350138236406) (.w4 175294922073384418 190915765371087914 267621570708451058 456487891254711606)))) (.seq (.seq (.seq (.w4 492690950231351 71004276999267362 54818473690080782 189227830337802890) (.w4 54854817693111622 104641155241679857 22448993489820659 312509807322924218)) (.seq (.w4 397800354317535346 189227834674976434 401921439741449542 443078347171373969) (.w4 78604303263145286 456485168157493902 180789125847096647 263959389535147202))) (.seq (.seq (.w4 350516393735662339 50879799762293026 258046671150188730 211323783718965318) (.w4 208930498916062466 157982909667809082 101408814363748947 78323528350239362)) (.seq (.w4 126737963147921610 82826943452617294 638474970792666 362339240154170142) (.seq (.w4 166144975299478654 209355524578159186 211464525343954814 54963836976961238) (.w4 175292289279398722 157984060723762994 156019590133619279 79167227445841474)))))) (.seq (.seq (.seq (.seq (.w4 126456501022951610 162347146200815226 168956907727653767 196967580395838630) (.w4 208930498916062466 103833903325058874 265087763255471121 147002705445064994)) (.seq (.w4 211182977289497638 164459354147493750 126744113464030822 282822361687065990) (.w4 70383866027174 13867798876194462 28359460750164350 40473085618225522))) (.seq (.seq (.w4 197531084649862270 166145529267948046 179091621825550926 202175790969720806) (.w4 205693678402606102 173460631761130754 204146111522870458 479427409213633198)) (.seq (.w4 162766231837283298 381229056245962410 103765944967574841 200354909497917526) (.seq (.w4 258046044223899834 211323727692630698 180925272015573386 186699911355634658) (.w4 318178661458319154 151090810213709517 211464525341857402 493677020912752442))))) (.seq (.seq (.seq (.w4 150246454062036761 177120528021261834 71226050816334 494352009688451774) (.w4 418920237383619394 180925272015577938 202175790974836046 191619865157506938)) (.seq (.w4 184582312112362034 179094464886027982 209211974069325798 318186207720314538) (.w4 443677863508512437 143908134281744202 165300017890398094 138138623045077170))) (.seq (.seq (.w4 106471155146755602 352068599132784842 143210103326576030 211605202694641118) (.w4 165443370946860658 208930499092615730 456486864771422010 115625078887195475)) (.seq (.w4 137753201391243810 240171635722358285 24422895717780290 221320079392179926) (.seq (.w4 211125583808158 417789810654120618 21464144161739638 182612356648482554) (.w4 163611013260184946 191339060214571858 191619865170876090 163898041763048018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186693099863872638 208931031508391390 183733648124453715 282539430693376938) (.w4 17250558062821382 320675660815990870 189227830378828390 302664032683103558)) (.seq (.w4 161783865527439922 209212652487639650 85082319958677162 171359331879555322) (.w4 286471657925841230 164456825650746230 397661695551673314 87754031055309294))) (.seq (.seq (.w4 78322819685486682 126315759195195594 211323783481724434 264246267461048186) (.w4 184582316404318618 196967812374542030 202180755955324494 180927750205019966)) (.seq (.w4 456488273525413682 166141831560079695 163329409458312262 213010674884088934) (.w4 179090852951698938 495048485879753038 15978934212562290 211323783558922706)))) (.seq (.seq (.seq (.w4 381192566187693314 167130769193246038 157992895448552074 180927750237787322) (.w4 16437331810391858 288591035420977485 264246267389611378 157983528105615770)) (.seq (.w4 16401266852302242 288623634289596210 211323715040649073 221287498873902970) (.w4 25267844525654102 302517462697841194 163329426671735722 125752779274915174))) (.seq (.seq (.w4 171360873957764602 122802265582010858 204712385601672054 264246267484509442) (.w4 493642373408563610 180924052261376394 493678154823309106 493605927349850085)) (.seq (.w4 236936718050726390 381191857506423830 186693280074636630 318178652868384570) (.seq (.w4 164456421865492149 132790302474837054 286479595141009402 138138623045077170) (.w4 106471155146755602 451281287305300170 318142055376168726 209353192422445030)))))) (.seq (.seq (.seq (.seq (.w4 211323783552243582 302664032864245626 209212652493017650 208973916709131946) (.w4 426470632034606529 271098072732601190 270540912470721130 204566833481070162)) (.seq (.w4 352210954557106 189227830493775314 489310787246953798 191334486168382009) (.w4 352773389462377794 123368947784814174 198655859079317830 129421552376459950))) (.seq (.seq (.w4 162485139303767834 456486417981052430 279303061413862851 302670736990474946) (.w4 379218818257726586 51441057430050918 70589956816902 415245983084642630)) (.seq (.w4 344469187077941330 263959389409839066 207805238962755282 189227409458533798) (.seq (.w4 344491555224491738 129416124288011897 196973524947373950 158544923251118714) (.w4 78605857283486382 200484497302294122 131945537976742218 166424581951526366))))) (.seq (.seq (.seq (.w4 485619859018059754 225677529807653906 263115179275524874 166427090254895450) (.w4 450576800722784234 79450815580672358 196966085723754110 390025734688020138)) (.seq (.w4 347134089532354754 394853766460540210 173464587399926006 108729320173811238) (.w4 162486951938950378 187817388819286194 78606390665622022 166004894957768306))) (.seq (.seq (.w4 228352964021128046 129834316663951258 198655974969249770 158687181051990674) (.w4 204145454611764426 152783795107508910 282006025929039694 158687181062092193)) (.seq (.w4 209360146053665814 105207335022827866 129973460767017170 143346859381689962) (.seq (.w4 456488273514006810 36803392266483107 163612903094694678 109150780861260534) (.w4 180932783797244610 158124231256252238 443962121626653086 8606161766578))))))))
def a7 : List (Nat × Nat) := [(2939,4422077862434444961693021028573212),(1357,42373564426161563589891850633996386321),(389,23097872007767137921219591729066508304),(1788,10953006325961158213315500975562892),(2855,2329629704409805353378112370144525122575294461899056709660),(360,500954467314530152428060734953383619067951),(1873,1027560961777922605481337397387),(2752,2676369850393388435560925235989924746258645004),(1683,5128631743989462442001),(3022,631425893117016728029200105606),(1484,631425893486005652698919166030),(199,1918092777595663792251249766355189087594446855),(578,119086646558915001112993931),(1926,91278585335810226588475399),(3476,344185717895182198050491211807),(2702,63140926262687324235157293817571844125),(3030,4665464302100897569329703516471435),(1904,42041723972168933525300150116124172427),(2447,2297249004440103536650390280363154399836987423),(3154,626470505960996887912634491019),(1622,627522726326167840279553675798378137608270),(2003,31513652258558990003121482138391742809094593789856556402860979318290716192304712232012002415635693640)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127158796875669325 156724943796375170 196966085723754594 430308012568417858) (.w4 204145454410962750 129834316663951258 198655974969249770 248054523256877742)) (.seq (.w4 452686600472827538 483130544033178194 486183286485097237 483084755404654730) (.w4 210626783282143054 253403579630294846 150805001338171910 154886147955691618))) (.seq (.seq (.w4 79448711013797786 196966077182185074 81984597231343114 443962121604371066) (.w4 105250387834246358 120275008280398737 163762917722762230 180918597844940322)) (.seq (.w4 107597127882707650 162486397537422366 466480635417269450 160376413565957918) (.w4 104644359353338138 78888136219101954 129278771356315610 78605797969171934)))) (.seq (.seq (.seq (.w4 146867594645933966 129412495383529650 180890883553957390 487311450093588498) (.w4 410463854901662402 100979687344905098 185573805421431610 452686596049802050)) (.seq (.w4 267485686356845138 196973503303983862 81985649498198538 443962121604371066) (.w4 466480441920394454 86908592552220158 99152552074086794 447336497024798798))) (.seq (.seq (.w4 129421273953538282 98072775835979354 367689335223031125 53692376201889742) (.w4 211130031211978 46937402276773890 36807880743650610 163618688270533846)) (.seq (.w4 173464587398353990 104507019096693514 162487441406243650 166424581951526410) (.seq (.w4 187546251882205162 168934261537576618 109145205823321578 187819841554551314) (.w4 167271296094114190 78323605714701026 164033488022214146 204145454351190958)))))) (.seq (.seq (.seq (.seq (.w4 485619858702578350 162766236130282514 204144518070342046 78324821458062051) (.w4 102389707952304350 81985649464645086 192155947116204010 41032689672983978)) (.seq (.w4 3448482973693230 211117140029302 46937389485064194 28641485934363954) (.w4 37520630455403754 166427038669280170 187537494444413586 158687181051466126))) (.seq (.seq (.w4 98029890903020746 88326076621754938 112804526551141530 290982984592853782) (.w4 196967687765308058 162203062812874410 439183235265434098 300124122317651970)) (.seq (.w4 29074341300601998 145879927901989790 98036912915943434 153338151627986130) (.seq (.w4 167271347633197310 17527892681232906 443962121597686594 78886813322515054) (.w4 372185315411168166 198655339647669882 198515323401867018 156011777606489306))))) (.seq (.seq (.seq (.w4 78606373437245618 456488273514007458 83771552862463 163890216130127498) (.w4 183709511278462186 80129100948054 39904711230294542 392869586022378318)) (.seq (.w4 187816508246263018 265783147552806570 13441733700031826 163472496485007570) (.w4 161366854509461506 215118975740613094 84095998826580702 4725797730323950))) (.seq (.seq (.w4 309276294029719082 160375064758653466 143346142154265098 199078217572487818) (.w4 166004023057514994 202462235193576302 180924099458307550 187256960065276026)) (.seq (.w4 153945558805197130 185563265674980173 76354784131878254 173459489276892370) (.seq (.w4 166013416163839774 196968293610361418 180923773099511562 485865692220298922) (.w4 488012903858111722 306470743793009458 180922737982775174 146444265243481746))))))) (.seq (.seq (.seq (.seq (.seq (.w4 450576800745984062 147004891603079470 156010501699342250 118575240342474682) (.w4 91271312875916470 79167979043490142 440158885053794498 104641520293055402)) (.seq (.w4 164176342664156638 17527892664980090 166988240548467522 456488273744041162) (.w4 55943154070751779 163895834352092466 158552189353690346 212278727891423866))) (.seq (.seq (.w4 40889873386901702 151091367287293034 128149216381709962 419228023463417310) (.w4 412572713835112429 412608452378302354 464372008378119757 147004672576394210)) (.seq (.w4 196966025757003950 204142104298455566 147858847092225543 486746528564973474) (.w4 314060689753449074 195133951417451854 162494021401116674 204140940207663086)))) (.seq (.seq (.seq (.w4 163893832604521082 177093921626067310 250984972927972866 47222446012956870) (.w4 486333236609752966 29073267301103118 143064735864918490 156997669889708114)) (.seq (.w4 486922755362063566 179103303965684493 288728362603980782 187547561830190766) (.w4 164176510089101838 210618236338245602 252659541872152942 3448483251821210))) (.seq (.seq (.w4 46937397623193618 209783071621424763 54407809683403438 348262253063079435) (.w4 418519830581674402 440160633287159861 198656975705290278 179092828432568890)) (.seq (.w4 447338751929292458 486930456161224882 152220846066703969 78604277515094258) (.seq (.w4 196965300095093662 359703766779104242 128005390955126369 225792967042337010) (.w4 40744866601973098 482942978429196563 327853899914747358 189938626044303062)))))) (.seq (.seq (.seq (.seq (.w4 415810152780466138 76069855999497898 327686092158993950 81443521627790) (.w4 289989931963187838 459864779230354746 187253549737902578 164175174492037530)) (.seq (.w4 187674684156479450 482912399452739242 167133015531787594 247351849517286646) (.w4 109155157388112054 164738695599296174 243271468273052786 191905708092372418))) (.seq (.seq (.w4 58197174339443338 71135440340406 70725688355662342 168961082147407094) (.w4 456491043769489066 109144858280238815 187264695558542542 482946040877352502)) (.seq (.w4 179088456300830362 54677199293328610 165020608774340922 70725688321580766) (.seq (.w4 187674684283356406 278071092912132802 76070938462721225 39196371942945659) (.w4 11047903585312154 61301555283297942 72843188721098206 189236291580395522))))) (.seq (.seq (.seq (.w4 191619929582143010 161497631605723686 225821783878632582 187687590669918398) (.w4 315575525803627542 441284398614511770 55944889090507586 46796578883442970)) (.seq (.w4 72833808667576150 89733865033074507 46237614456115702 163889692399837962) (.w4 65655694202053018 81847785309274722 46795414804435778 165729750773077770))) (.seq (.seq (.w4 294921465053648350 493425220453462 212611823241310 160375468464474198) (.w4 239189269493392522 239048145193600334 187687590559418330 213824413606811306)) (.seq (.w4 315605228744147098 25126643187917226 72838945287374130 385839089473855915) (.seq (.w4 11476039080685730 27661262469269334 329121494979248142 72838945406133370) (.w4 194465388252959374 381756009913588225 5423622754344666 9395638253195766))))))))
def a8 : List (Nat × Nat) := [(747,40047456018178717625214689110236561486),(648,4783854250887355277895847736583444350640963601),(1636,1427420574427390835442250024712528139919925280),(2656,1188498911164399762503215194246),(1508,46405531827771635718357401982670961498895556255789),(2978,3359637318092918439352080196640623416931861420725143961665),(3456,18819063883848076475650480737181063082306049540128),(131,223815739989402667999913835075662423529805751772043410444401467439),(2462,29323116189121571416817528034802678576125264920586),(3223,360716693030871325604083891549248813016328675309994118),(386,215081553198083883800115405869030278684701),(2973,85406103694084243031469849819163656223),(3459,2629952435507319374330141458463654799690614130316237176849),(2555,104502195504498938923265653180348483403727300916053223828171612204),(3457,732329861714514481503860496554732106645643),(2689,10425475487314911838944575013478447),(3294,62267058988817065626419272),(1360,5111511406141454546206273676107805),(1604,5111677311869117597247247850364957),(466,7832025065097185782424237768187388483400471892666305721044659065638432301112711397393),(2091,3163259383953513478084599999985114275570319844084086423569),(1381,25913420849395362304984969257351993617952911450985151785476101),(66,158854820760139711772500291395066090769878860149061919440964415526228470399995643697589532546130066757472189677707279)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 29063710840791817 93103563282911794 65656445800744454 173459609791960034) (.w4 404277371016126638 59180958019163542 494086631654906 225393379036299270)) (.seq (.w4 163476636699006742 46800251001968138 299707776516163314 239193388102652558) (.w4 193586573521651022 39063587930878638 484076420231009694 328561710528397950))) (.seq (.seq (.w4 44686310996645126 239220768522048894 38070295910885621 49330132698212890) (.w4 75089791750438918 328561521667941746 55950013010482442 40049051938653702)) (.seq (.w4 70722046107785870 239224449444807926 447347337639047221 104640712883254742) (.w4 82545549973457806 182612296632046798 26437394331931458 102954758115627849)))) (.seq (.seq (.seq (.w4 458079271353397978 81701026473258541 458035445267764374 92086610503213346) (.w4 200764434556979798 173323562169079374 429895975131613374 165020612848722210)) (.seq (.w4 116333420853310126 186412393402405822 26394333017478134 237077266291045038) (.w4 38074565163417610 219349273422139882 441284050500131062 163608552169211002))) (.seq (.seq (.w4 275639406973358630 338549798596974854 165578486419756302 70727836105643434) (.w4 162632250271928974 237509249828459902 482977239471163374 76633905596011749)) (.seq (.w4 223005892737408667 14709247409325650 6234440378811734 160792677506421314) (.seq (.w4 484889716488345262 456766325291289078 185570395065486238 5987057859756550) (.w4 160797599238133282 173461473572886190 78335209541310158 262690209342109198)))))) (.seq (.seq (.seq (.seq (.w4 321198939355682510 454657560848177810 161778299237109526 294917926025762046) (.w4 484889708146923214 281841678968361302 234832725163184682 38070296079315578)) (.seq (.w4 223000798758376310 3588808101265422 167139650906816618 143346919537185318) (.w4 179097454197672234 185527304773506766 38076265935614586 3450295568498778))) (.seq (.seq (.w4 51580291629914306 163471693001721270 82548324538586450 205411829875151682) (.w4 209499065437885010 78465215211188154 3497183748098642 168965497335913101)) (.seq (.w4 212871307504199062 180923141707339006 212906689440712666 39196389087183805) (.seq (.w4 40328559674984302 288028661015057478 455215953843917574 104084110900531906) (.w4 78749056521800614 70727084436952906 187679164058506342 163751806584296574))))) (.seq (.seq (.seq (.w4 241018053524918698 147011398457695658 126456543979966378 78604513702120070) (.w4 444947747900424290 143346210765607434 302661683274648602 267239236891776518)) (.seq (.w4 76353916505363665 163898041691345554 485487806880451847 82546572281579826) (.w4 141091958537653610 109005559310389330 144470161111686283 93246524640039434))) (.seq (.seq (.w4 105062925280292914 260202362508217246 182607842513856537 293937440822465110) (.w4 164176342746079106 202453396130959882 198375217296774270 237637536189163547)) (.seq (.w4 70721539266913166 237637536374359027 915899655193134 235813863144362758) (.seq (.w4 183734949302047814 159107460939584722 126179312461746590 91836122848766042) (.w4 161501278152103434 317720611835417282 161924534261845514 120826048130648974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109006143404443946 431468980816251302 126182181457957989 187678545384507354) (.w4 136172301277670434 166428142728320546 308150363645218898 202458232370049190)) (.seq (.w4 180920934091787834 317720611695178602 104081426547805706 162344019421368298) (.w4 95498325340788386 332329561751883114 191901425921241978 434250556345628106))) (.seq (.seq (.w4 198523393620389938 44689218624098282 257070395148670078 161640916132371138) (.w4 106482042699188870 163892664513795290 203723735839214618 120826048130653482)) (.seq (.w4 262692730815580458 95494073155394786 376834767938560567 72278079908450) (.w4 70726109231917554 198375221645489018 52153300698569359 191761689162219522)))) (.seq (.seq (.seq (.w4 70734737823177358 165161526580950542 163753700785069486 264383392955445942) (.w4 102955874625328706 180927445295106550 166428258445243242 143346090711520458)) (.seq (.w4 95495318695907822 168959265437452934 126462329350855818 198372816401535538) (.w4 638337705746999 482946414403723138 433410890370195218 187819188338100302))) (.seq (.seq (.w4 191760783011812870 482981736551356118 98734836627615781 165160847971392486) (.w4 239049485208585338 6545863086912130 162486440570585182 198374646095614446)) (.seq (.w4 204426297898374622 444946463729463370 489105252907682090 78324262892014806) (.seq (.w4 245248304219758714 482950752405886054 239042626167582750 187256307207054202) (.w4 80014195033448858 145456405525498502 187822023125307474 109006186338394950)))))) (.seq (.seq (.seq (.seq (.w4 444944307626382854 82546224238764598 138042222609503658 308045188522254897) (.w4 292678542850990209 49329681533048886 339543482393755654 58196912431375678)) (.seq (.w4 165300391288838798 264517473081829894 433547465983464018 162343826138533614) (.w4 92830085327423666 167272232334854750 280567598667732514 433689015119715082))) (.seq (.seq (.w4 166427090244541246 143346090711520458 168959841014452718 160376378962549898) (.w4 308013745157376502 106471820585415014 145458248060570246 163892664513798710)) (.seq (.w4 317763995162185066 317722548811937253 143346090716639590 120825652901776410) (.seq (.w4 457159951879965338 3456085287701358 308147129590811218 120825652852886170) (.w4 28795683403506231 370913773186651050 168960584046416350 96759967565295058))))) (.seq (.seq (.seq (.w4 370786856809730550 162346742463661298 262692043390653566 133221779238368662) (.w4 104781716604391026 143346090582545930 175292229052861466 263959170401903158)) (.seq (.w4 72144106664622 187534428052594742 167271326159279322 433697454837404226) (.w4 164176342699544334 162486432077518026 120825652852887530 501661176118711774))) (.seq (.seq (.w4 198231696708145654 175291666503763186 198372623187386934 487162997674586798) (.w4 370920846943126322 487738361040146910 143346090582545930 171353048426678570)) (.seq (.w4 333063801633216006 9640816452632582 361638250117147222 40322426504414686) (.seq (.w4 235813317688628434 302661683315020714 109005559306719794 96762179503196458) (.w4 355177222 0 0 0))))))))
def a9 : List (Nat × Nat) := [(1958,76169705914385301068718152),(1584,1272640747137802428845249749023),(3232,251449898189634949513338580685903653539068363474526212),(25,4128617944106690061422942899629679573296400863775042040785899199329900381139714031623),(24,163817012592142320598753418),(833,4995647350375817302192949719750007383678107720),(3290,71450893416047793928943978656846954568),(1848,1062214518091807960685534609546),(252,174245675893554384355406091336580497440788),(1699,190088385879653040330024666950464979611288003240362001),(2188,618024232730625356539046215586664657707147),(2189,4888570807740807626516900335960136),(3564,737772219224561549894513309647933285187656),(2061,22016477897606538490355983945578145650973902225480),(2033,53219840009878596878570181532113024351544859223900814271972208907662881889648156849995790),(2709,113994654461846347827837281511354557682891753438145636532112648831115117002762)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 381369462917114453 391613810301534301 381329103319676438 243551951341687370) (.w4 242006845228650270 150240462208436814 78604277520732242 184590446666252402)) (.seq (.w4 290135853892186734 102955522288981498 198657023016110942 166427081751466554) (.w4 161499594473411082 308150080248285482 168960291984840158 198372434196499134))) (.seq (.seq (.w4 243689526526718638 472534679319940582 196968177703399366 80575164962378190) (.w4 472575232381880670 162485839511496685 3307426874372782 384992323576076538)) (.seq (.w4 434955218647189742 28780938924598214 163477568682132722 92539835808944698) (.w4 96762179441464182 139966007077310986 210762122317336914 147014727128389450)))) (.seq (.seq (.seq (.w4 488859682456275130 489135531047458310 143346081941233718 359703766773991702) (.w4 199358026300992977 278457622937153482 472108807471435786 198657023049665026)) (.seq (.w4 95492883521934814 143344076176165566 370886969338432538 281276465682518494) (.w4 180932964514993646 488011928855713426 359659747618524958 472532295722931326))) (.seq (.seq (.w4 147002967406219566 99997604403023786 78885778217306462 104923003834927290) (.w4 262701441039666082 162485804831940662 196967125217646090 168958299056834838)) (.seq (.w4 456486993615063742 77174523469879 44829909133361338 452405297205287978) (.seq (.w4 310119374531138182 141656927182068770 302662026878717834 81843743777296946) (.w4 168958269069136374 108302576273001150 456487032219570798 356986615679328879)))))) (.seq (.seq (.seq (.seq (.w4 21046162580904358 353310855857490 6685239002857478 259736053851947194) (.w4 162200859708950706 175296597107085882 108300450236795546 171352829292129826)) (.seq (.w4 279971513929763510 189227413976319726 25264292619950770 70375200337950) (.w4 62457154579005630 429192196440568426 187679524775440295 294917758476033498))) (.seq (.seq (.w4 59041522017969162 9640833632501782 187532945948344578 263964208322909286) (.w4 163898041691345518 95495735317041654 157982909567537926 362087357619310086)) (.seq (.w4 295337827684778581 253262129119173598 29639872379560542 179093438578889642) (.seq (.w4 126316377965530622 163898041691343774 96762179438711286 144470186551087738) (.w4 488406336863670666 156015239125866342 122664787885231670 144473210290639242))))) (.seq (.seq (.seq (.w4 184579546431532007 232295370110599170 160375352396025050 163898041691348302) (.w4 171350806371176950 266948776867728054 255101551891389129 253266574517802110)) (.seq (.w4 148411991607546034 126595769588582594 126043625816919570 290135797617991074) (.w4 163894979370233802 166425032927545926 114492998426373094 200206432552946986))) (.seq (.seq (.w4 196968293382952778 166849302708554694 141663026023174070 162625395646730862) (.w4 103374990308871118 373591508095185582 64675475291180290 776038383819446)) (.seq (.w4 14285316791402510 253825667370647778 142641763193132602 105769125532079606) (.seq (.w4 171350716164280942 108302460279130806 187815902774102906 187254142555335654) (.w4 141655527030071706 128007147494644770 92584013875582586 232432551331565653))))))) (.seq (.seq (.seq (.seq (.seq (.w4 150418269633845238 36391677079005217 150383729422698366 163898041691345410) (.w4 238877739266539746 72273778513594 160657308610659146 177131591940375554)) (.seq (.w4 129412439387220006 7964705739968470 122093484318594174 210618678669152814) (.w4 152215326940272194 99997230443466682 187257406813050334 95495735383499162))) (.seq (.seq (.w4 171360573053670082 166427146044770998 187818587090390022 454066390015880166) (.w4 179096380321894978 395410827772627122 166427146044770970 177122482197433350)) (.seq (.w4 168960356541863114 253271999042854967 146864093990428482 166427081587232678) (.w4 261256644872047622 148837622991631914 141234564366012722 93241435819935954)))) (.seq (.seq (.seq (.w4 106340635211407214 290143013208394522 81842545424806850 108302576240891514) (.w4 203721867496591370 464055538776217242 308721740297209162 187819269935661358)) (.seq (.w4 453671612452639606 141665744891483978 99997230443466634 166006046013983362) (.w4 196967116724573386 434917269407863246 2745285541964522 168960820132775038))) (.seq (.seq (.w4 78324894306480998 166006046013983694 164174689051284090 177122971826327510) (.w4 160375369752188106 272928420335127418 119706019315127790 108302498877871230)) (.seq (.w4 103376527905460234 132236941795495518 166430865765370382 158685871204535302) (.seq (.w4 488866588021984862 386548784745910798 202310223290250002 460040559331317370) (.w4 142642454616946269 40476065385124342 370470293062620130 88884307538419806)))))) (.seq (.seq (.seq (.seq (.w4 227650616324723174 147013249562253154 241019350531772330 87330345362854190) (.w4 83531605684852258 78323609957894346 279026804662416966 168969392947540838)) (.seq (.w4 161791819791677022 202457051176176590 198514636209984122 302660811439280086) (.w4 106365511661457970 154720629571002357 290143941108631754 106331328289379454))) (.seq (.seq (.w4 202316150413790814 166989383017502330 441109719224357278 84656659678568062) (.w4 78885786849840086 434118266955696306 456485348861882298 154326475381059835)) (.seq (.w4 106471163451738306 278140281849057930 278216292875573022 189933763898179769) (.seq (.w4 164457104831616274 363322628878439678 147285658176139194 127158710951940014) (.w4 155027048587659466 102535788091216174 202315295878092446 177122482199139962))))) (.seq (.seq (.seq (.w4 108302339991868042 440024757631786098 129140197500236462 108305316400542658) (.w4 456495471970423198 432698359454801011 43560600251084358 187817577770192070)) (.seq (.w4 187257668838951122 429896069564270798 485193064517145854 166567376715584638) (.w4 163611004712850502 299423484271726874 136168616117477162 434107173124902990))) (.seq (.seq (.w4 198523711448486238 327676759603876778 21183137667688398 775857948263762) (.w4 47498904467603470 315886720733873470 434915474050188394 44411983022730910)) (.seq (.w4 47504535428076406 37512006142988910 402416770919240618 191901426288624746) (.seq (.w4 18226649750770954 158124299975464146 154042285719753114 185567783770199010) (.w4 440020836296365690 4349879586770 0 0))))))))
def a10 : List (Nat × Nat) := [(443,204304411926794085740017697921144227317864292937891871),(3226,11852222551584960531967476983537299740662047422204529961328657),(3049,10425468053326893173421594078429189),(1068,42041886295828619637270485163096539305),(2569,468782018367117334655453465483773782926544343645871115931766197139170693182857233),(2809,49145847378708274507193492459569727863434223665224),(2952,49328501632257338645079232776797691434257515667616),(3277,344405803084283661575918270630944381689888),(3268,175866696067543536531450624792202480972390916121927697),(3479,42041663164562363966099550266396483723),(755,2821372338866086672259172584486326406920912968),(3134,1551065846708714789020220937303176998617029381082680737926),(1976,2636081669381944646287125956637167437547695283000166187146),(1820,23112682204079188893965533297363427949117736337480),(337,128721027384513016054692640636698233097337613932822532),(1012,818938879564204530336858380312336149718697055575710776068294487855791881476177968)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162776161889095633 78328338732878834 198938497961898034 43137458726613678) (.w4 259734344189120795 68620200867595674 54267837600958642 302670178780124174)) (.seq (.w4 71150056985792794 21476642803885982 191901834138026638 59461604053558382) (.w4 59884434846713890 189786304786012830 59180120314418462 352619021019386))) (.seq (.seq (.w4 205271487554324118 456487109804233338 161362456195400335 151789141544737842) (.w4 54259866039553094 167276089504895626 302656988940014874 118261601732727926)) (.seq (.w4 182330048401312838 167271600928002482 464544257759977882 326162503110699337) (.w4 74381839412040766 186130119755894990 166710480744035218 167271583728083142)))) (.seq (.seq (.seq (.w4 33425787169215762 371872638546151078 186128702197141710 37098503891002422) (.w4 464544257759974018 157420561135375533 263501443897037198 123220956121993706)) (.seq (.w4 251432387204550874 314059079117243910 185985723018056766 436928541445133482) (.w4 112946359302031910 441847734914321154 55808472597344314 184309951073293406))) (.seq (.seq (.w4 328135250564555162 75225495356249798 369084859952730630 333490906896860922) (.w4 357627327480366 59039378735826582 23016384149394706 59461603891942034)) (.seq (.w4 205270692859028578 210762322719912622 456488101879032146 175150546946268383) (.seq (.w4 184437017523721022 183632939671688258 187679164108706885 70375607567290) (.w4 192042159092335926 147427296299561646 196966064417874198 456486675791287926)))))) (.seq (.seq (.seq (.seq (.w4 123220217519576695 117700820498192166 163471693222581910 40885668487273147) (.w4 70882025734946 185567985643099206 435662943443162134 332498327222300058)) (.seq (.w4 243100344944890450 28219294564156570 179088456254423518 426228833034376346) (.w4 433837861788656898 164176342697711110 137153718561085050 123502143354244906))) (.seq (.seq (.w4 166004499873074570 141490554082627902 428902450182164438 231033418543465210) (.w4 27374912908239982 395262097187078566 185567844055319006 191901426018620438)) (.seq (.w4 189093350873175306 163474317656528350 129131277841143302 165301246140949738) (.seq (.w4 163752261864197946 155343742382181814 96342703048567269 9643028643386118) (.w4 16830192274182850 183738582988301454 410747709315290266 128147885110269182))))) (.seq (.seq (.seq (.w4 141795409740499534 121952794048401338 198374418464312758 90427974656005754) (.w4 137153748469884138 129799889333849898 428903214644661934 161498778692955822)) (.seq (.w4 211559471845946 198374645960746318 141833269957698794 41313310092237021) (.w4 179089315205157698 189513175083587078 13446290799531286 72277900722890))) (.seq (.seq (.w4 395266272049702030 359483057925980638 29210268306977674 120269042344200362) (.w4 164182239677719074 58196379690407190 44121715909527282 395266392230924810)) (.seq (.w4 85220510665119238 92820340322798134 155307484571961522 102811250379264834) (.seq (.w4 201610392854400990 136598267504825938 211559658225666 168961215432172878) (.w4 189085009804209122 332498370179313758 456486229080740434 187396366334210955))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207658982659002886 426092759927172782 14853588315214394 336010759935689482) (.w4 395266199059502414 179089315114189278 127582516850266058 464226932640909506)) (.seq (.w4 196975410152543094 166004903673933210 201049272531359238 163471637291538018) (.w4 391894830234374079 179089315205153942 164170793456186250 175294337932144026))) (.seq (.seq (.w4 137436211318829150 71797130465082 165019771186652302 287316448070644619) (.w4 164176334097424830 126004512657052270 295481915299662214 168956628398448470)) (.seq (.w4 298724594442903898 156297233749448342 147285657882923150 154321072019146938) (.seq (.w4 157278831338000694 309839308086119754 200485184472945190 189931023896221282) (.w4 25122052017952026 189090863681439474 161510435010186634 196975410187796934))))) (.seq (.seq (.seq (.w4 332504851229249346 136591786359853650 452265636793660078 79178823891628418) (.w4 289289044898812610 309839046093250394 129131277876794894 185568148861556322)) (.seq (.w4 435658244600574858 410746545338652126 198374555904451818 223540484328853290) (.w4 14847927443597326 304485880565901327 191620406425888746 329255356208973354))) (.seq (.seq (.w4 191905819607105958 10634069796427090 484353359881638982 185567783702956742) (.w4 162763796515588482 187260426144383738 70779090440718 212577284334734)) (.seq (.w4 82407660093646158 168961202643211234 185528077907859226 161778256333048854) (.seq (.w4 294920563131220790 154847305419265350 258895137574162310 201049654831026550) (.w4 15978998626195038 137435506776413338 137188052347196618 453809197317428325)))))) (.seq (.seq (.seq (.seq (.w4 117025654859438234 328417953650643462 216387631575278474 307026366610347962) (.w4 48210683796071346 4996633974211550 70375210026838 189508128650765646)) (.seq (.w4 61859282419258702 431537387785491662 106048229458120998 265261125316194686) (.w4 429896176731097277 253404296916935603 78605806550063926 135041728286886098))) (.seq (.seq (.w4 151928891206078202 252949821619507794 156718673205204854 79167261782117954) (.w4 134338049487081202 137433904891630222 386008985644076451 237460223829290881)) (.seq (.w4 187827202740258898 478859306325028707 480663683415221322 433380581731407186) (.seq (.w4 296046398744242882 71707182688837390 384962212677615618 478899421312135410) (.w4 79168030746161457 118434215071778994 198654085207362982 365436537938227886))))) (.seq (.seq (.seq (.w4 6968088742139954 193879000665097974 211121569994122 70591363111389138) (.w4 45961688471242046 160797513368545198 365436537872560678 294493407032706482)) (.seq (.w4 494730963257078 354030866703122438 327578321793254718 44408581189207330) (.w4 187396967387441634 387288168429064690 270149223186238765 180921337761041266))) (.seq (.seq (.w4 157428815830787914 387244930958299274 177121790657761186 37648418618938578) (.w4 451707876097983506 184582144605884890 451737073308079358 456494582826086233)) (.seq (.w4 372604899284004255 211320824461331642 148976689660237694 372610146866148014) (.seq (.w4 140108234989974070 114634186884450498 372651615704258058 445375140061722141) (.w4 114071219874499174 456625278822197598 329879930 0))))))))
def a11 : List (Nat × Nat) := [(1012,1551065846708770532716274365123599709931814846342500040776),(1094,6490846480831644696334814501330992),(163,12103692845799706052339568973375123072896715092831158990610437),(224,12907198669523106434876600286655657342150077675378576466452485),(1847,694218402732271839551628791120069905596550),(1304,2497961165881269556550740894395347512213274657),(1296,3579612650200267873514267207925752284695724037),(1437,347127563579462398154177487524746690519179),(2117,132386786208778610403631239),(1710,694249473538115076282384023373779326877850),(1103,631420452655680557568182673565),(3298,42373909284088505365269298775243218973),(2563,5798408828352708578822752148979284454997630982),(2141,2497827758077800488010861293052054280469733381),(205,741120035845578020509909427139508084432857833170917786505567487660223673300811781),(974,42373929566498108832260606756672569377),(247,57676514565160295058612865305095524321858936611485365030297053563715533799429),(1884,1459110875321376697147899423581728901849296896663656710154),(2284,4746655832983480133605468469805190),(2181,2843644497687339937572305287145629086508957726),(872,23295470237595956272250945487517783500651395858462),(2742,85740317204866359578002228404520607789),(208,316950433158321359142695182353),(3032,1557169635290633529575117951080045114172473561494392659974),(2322,2497963888138764674906787657646551677201022993),(3415,97019617780320415235907589),(2327,240215150854695049087064680202379261907252224419160068),(3402,10425351676686150163223301595586564),(3040,2286082306263729940921363238935919585686667308),(2539,6428518508621869605708642303108035177989250130290173131497476),(2751,694302968831839195902050334188294317759268893875418518383336756486148),(3209,5687729920673188801494877435477399235987769919528427406698123231894839300),(2919,4178683994221541964478223874088970),(2647,1086988432701128342901565612191),(2516,31708135875015706047795935763473758201714555760864365968435892849747487791573502044127286)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187536077069035345 36663264791434310 198657023017026554 171353623821617658) (.w4 354215004729445010 357545021606404317 357660054873769242 46935959069466846)) (.seq (.w4 193453760359081911 279724792877356414 72973850197297146 452264271967586299) (.w4 78887638274617306 198374259543705786 330148894220949002 171353499394839621))) (.seq (.seq (.w4 260330318022509590 128145557160014281 78885761036128606 429885061288626374) (.w4 134308832197678598 78605832300072690 93700593665516710 257765462438392429)) (.seq (.w4 167131829953038950 93709913745199302 137441515727430201 151086484872697702) (.seq (.w4 90568347070305798 400297213400917166 51582069800249598 193871802492452870) (.w4 30753040709031246 428451368000881490 336726091363976254 369234638653425070))))) (.seq (.seq (.seq (.w4 95214067140208390 161362177011944086 224271894536202778 336020754345952774) (.w4 198521585767879278 189505396900434490 192042159225902362 25264606131586426)) (.seq (.w4 67204064152716794 189934807736714354 456488097413267842 189651894012519119) (.w4 59045662355039486 70727418709450 17663824286131174 219349379989080222))) (.seq (.seq (.w4 254670337436755198 52145041244104302 346960866138461762 72840500338432298) (.w4 369237016723554686 211121312958206 362469824639731522 191765786794985058)) (.seq (.w4 254674546191963522 427773646702970314 77621773717547762 41589609305150026) (.seq (.w4 244955860066544371 295910411486439046 165446918586439442 74803776850956782) (.w4 391752967376380123 191760778868368486 200482143502541018 67178922484109898)))))) (.seq (.seq (.seq (.seq (.w4 238379049389333110 48067708768297937 72524838231016906 323631839510595626) (.w4 205975101880603994 70591423537549878 49192848465929318 72007322764630)) (.seq (.w4 386791864458484342 329685041928547198 55099996075917314 164735598944780790) (.w4 58197238842829695 386858778965247558 364723488297527793 184590390830761946))) (.seq (.seq (.w4 191900661434878454 456487882763212106 266206228662626803 11762144108422966) (.w4 58196731698937862 216525980949490418 191897934210204126 346184889055122750)) (.seq (.w4 5712141483318285 331507267650656326 244821071103197206 166990989266334558) (.seq (.w4 193449598535537246 427772865035310470 400306722105660734 65374137505360126) (.w4 358961656371544082 327714369434626878 427785715862810654 193305309084586634))))) (.seq (.seq (.seq (.w4 191760744381748542 59040645544350190 244815122595622783 14003386534528634) (.w4 43566381172599614 77621820817616766 193449516932470094 17667483443991942)) (.seq (.w4 70017266850825374 434957327463425678 72842780932643150 266345698872460622) (.w4 191338471679267466 17667483444123002 295913623047472286 244960872075165698))) (.seq (.seq (.w4 77617263885100002 191760744379782518 65383831560552951 58900071465818878) (.w4 774062676707070 14003794882002958 77621773717537162 350407013706175806)) (.seq (.w4 95212207711261609 377814196697767818 173465356221231086 346152853117932566) (.seq (.w4 191337715845370506 165301229024907842 193727521576133610 78886259251415218) (.w4 78463548616673470 456487899844521914 177831718754626035 123359559350170958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181768228082094986 70732117923016814 207522484058658826 78887852937783458) (.w4 79307999328143550 193313723096313786 312789130296497406 72973983347714310)) (.seq (.w4 428064721379857034 10209371492389518 369226211641065490 70444969290309810) (.w4 163894644376405750 398896757709670558 171212070339150886 221875556025175038))) (.seq (.seq (.w4 144891986839145906 186975381996115754 83956283566133830 430311873751714131) (.w4 83955974443437642 172581908542592814 191335177535431410 432843472348223278)) (.seq (.w4 83955257054139246 10214997939925038 46246955904466962 163901868676688482) (.seq (.w4 166850144491475598 233558880796608474 193735024857387614 165727379912197878) (.w4 59191390581368994 70449805398444058 147145375675520390 127299461325064842))))) (.seq (.seq (.seq (.w4 79450600774240434 353332109992855758 193449577060173982 456487899844511182) (.w4 451558729067570919 432138394417049382 324863680579049262 198375010246165738)) (.seq (.w4 147424929771918382 410885904414870106 135888098847165086 431717311734385171) (.w4 456486967744077954 3166595638534819 205412143336594002 218536412315064002))) (.seq (.seq (.w4 189362391519931257 319839086325896882 104218517557546290 104641348798057366) (.w4 448051823762804958 166003533365326446 187824973782389862 163749418508944602)) (.seq (.w4 204423720985761294 189087097185703182 187396340320769286 23157370781767374) (.seq (.w4 456484781582516998 37507629725813239 187649053015480022 205411374518711618) (.w4 232433684435801794 78603646172465050 777253942265482 7252136324439490)))))) (.seq (.seq (.seq (.seq (.w4 177121446960772418 459439809563273030 71425982661464658 223430257192931982) (.w4 315610807847293558 161499006132888770 204708464471640362 189368061062354646)) (.seq (.w4 143341688242246158 164182072173734810 198375745648001850 48062683371082250) (.w4 456484326318606130 40054497985988403 74950028400363658 204708932622951618))) (.seq (.seq (.w4 357686558219609283 77624423595443510 205834854005282054 183733884488293379) (.w4 97463582319645230 204567718352727978 171352829309425338 163893781100304078)) (.seq (.w4 419901324012852931 163903053778847198 44405024792580558 129834368220309535) (.seq (.w4 93523070053329214 127158710999779766 154745599496751306 136167885965306594) (.w4 81843859742855662 154463015293006510 398501572085222354 177120661149519270))))) (.seq (.seq (.seq (.w4 181763366163915134 346155365620983618 98592337970410886 184579967057202514) (.w4 187534058367287810 171353606689859614 189197882608128494 46808028913149610)) (.seq (.w4 482101786792268238 98598123427531634 18090400187224626 361349224437581962) (.w4 161501497184818038 66640043974955578 207948849627334750 189221555572908994))) (.seq (.seq (.w4 180919989282351862 44405024926927730 26782972777399878 75365648716727058) (.w4 322084088196438614 356142822299342166 71826939774806 76918558626097910)) (.seq (.w4 30053185450345710 147425776042874062 107878899138235702 162625919541381430) (.seq (.w4 168962774560483210 187402718500029270 177120880174639586 301676413472408614) (.w4 304908887530868050 175289896959157930 351373450 0))))))))
def a12 : List (Nat × Nat) := [(2516,22016165668114788705059251995961804314200066498617),(2540,1427419215789617109596072466859871778183053316),(2541,6510970433508018609629846355525636),(510,10506605125427397683147454858870788),(2345,1265251798062971615067019657403),(1849,4884198070558934515294075540249630734958469177),(2347,631422265417157620713284255878),(1073,5172640919436435974206162765660250),(412,2497857707578955477784138431670899482198343740),(2623,901253295739501484146539503633),(2227,213113631344102827259010064144932492090943254042961584336721633285),(2553,95044101584816328671149141910482039213673357982801936),(2102,3150906624593634798023699853730227088020076051339476705306),(1693,5753766506896794253102466441154289295442550810),(2292,10425475487315022550938613111652357),(2342,11693429366124632134612313433988151926973184319514),(2783,345762610370235732485785539918861869228058),(2748,21270224038764377901651708873927811098),(2459,34231677764609754482433666922618355777),(3039,699662751954491185952833801131550864556061),(1892,5731637264011191795325614498869664680295768091),(125,345752475006767872502512911814258420072477),(2489,387645772698641509947512035777270419732590191354052625),(1483,318539524178853098341130584386871415242768),(2308,155351653743870271195062279),(1291,7600842227589552078894),(644,2509114261570318904753088947661342843961835530),(2216,234989918129470173022925777114836978024421515285856266),(2782,85738045609641887319148909433324707847),(2513,113043640468016186544955399),(460,699654778168663285922077696007406771904519),(3418,21104029974469335809711296451885531153),(2352,3407722142207713659234208360726535),(1792,20771155016057398029757148018681978887),(1456,7801848746091532152784536197916624817405727337368141776731417279598055315470253432839),(2567,23097912592393385410373133358080426009),(700,23112771411141543710712936470786836905053578682400),(2474,436964764934923044110550658465437220855836),(2530,12756542076190737968783605440989299012321163699365540752777244),(2680,57449916429104524500797269546263516537256922822755899715000662214489439207449)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187251780511405273 377287654917739058 253401599530568877 418627153188033558) (.w4 377255897943836850 177123701918207314 163326995584324710 184582217751404926)) (.seq (.w4 175289897133086174 187256457396291722 327250397925676250 106472396234889378) (.w4 81279209125513402 50881668109243074 103100954435064386 180924280109344214))) (.seq (.seq (.w4 418629433870979666 186694126360409682 44405024791398914 247205950366192827) (.w4 104640944948196474 108440767088363698 186690775910780590 103095924837520602)) (.seq (.w4 86636518230824062 187678433748126262 179089006099636766 90145554686227578) (.w4 16820477099452074 187819875560526318 168960987794576246 420177343521069938)))) (.seq (.seq (.seq (.w4 29916094670374026 76914392772706818 247210554554778078 418626049689588182) (.w4 187819875560524658 184579967078962038 420319370362398667 72024498571286)) (.seq (.w4 166854856268394158 228775511246312662 433553148124532746 79167833026407318) (.w4 472670052342368442 160662780258618354 133071618541171442 247210554794248370))) (.seq (.seq (.w4 160375369620722298 44405024791398914 81843859742852678 187256577813451962) (.w4 456487676426129934 120122725868936051 243125258991872447 179089005863448226)) (.seq (.w4 82978753199286718 247211117373231810 44413305556634482 164175208657127562) (.seq (.w4 175294273554286870 186737393573762250 258612554447000645 18087114543015594) (.w4 184579967054976218 18125301023183454 164455790487213261 21183021668053522)))))) (.seq (.seq (.seq (.seq (.w4 211121442073518 353885846885052658 258610707611069082 90150416652110514) (.w4 456482556755380502 182608010010725043 118716785261052843 119982082784431274)) (.seq (.w4 355016037528306602 183736551468897562 383165051389257579 41447914197421854) (.w4 372749678543180330 320534665888999762 480698153728940626 321665869946885406))) (.seq (.seq (.w4 33566537427255586 492600712823674 47370978866561030 161497696008078654) (.w4 90150416652113374 28222876679476350 419939411647726046 156856442773901477)) (.seq (.w4 187538310483350742 301675790633338010 419899601781208022 163891745254480606) (.seq (.w4 134057506577388670 18085280645845162 28220699109426406 120412613278402838) (.w4 78044664806444830 44121754518358174 28220364110631798 327109621775796814))))) (.seq (.seq (.seq (.w4 353613855152215378 415388116574995050 183738363808646126 77617989845982390) (.w4 95355376126861578 449445682461876150 160376378940264942 81843859729877506)) (.seq (.w4 92821529847071522 427642567940879022 147858455368926438 183738363942736234) (.w4 36667108654650578 243138259905483298 456487272755831258 451141026562480895))) (.seq (.seq (.w4 419330484154609870 132226201479356234 82546202827887066 481642201770037226) (.w4 191908611735234386 64809920654023026 6544505809469454 263959170329023034)) (.seq (.w4 29065424951513586 459404325358735862 433542973279770230 77619115142230770) (.seq (.w4 487728976504491026 64817273614962282 95213822341878534 260728792320510622) (.w4 143344797797388782 308150393695439362 82547431418303510 184580349584151234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 459135757095212002 77622331924743158 131947123119953098 129837404822253522) (.w4 119147514704497554 105063569573089222 79167261781855250 93241435832660662)) (.seq (.w4 120124456575645222 29065042517757930 410888618720826522 459020474456019406) (.w4 456487508998294374 183733880249693735 104221051888153958 105063569562604458))) (.seq (.seq (.w4 456765934450314258 120125508744448606 29065042517757930 82547431418303510) (.w4 136169247394959118 168959501735887366 308150393764000502 111963287735473122)) (.seq (.w4 295061373560893394 118866825804319634 78322819696364290 123651909153140698) (.w4 120125508808028930 410888618517794794 77620863105831374 187251784581846230)))) (.seq (.seq (.seq (.w4 102682005948403478 456768984090088602 318819270024172670 37371376037989010) (.w4 187507250333942798 438468742429609890 196965128320783462 108724694159657474)) (.seq (.w4 305617178342167466 438473217915814934 101828157841025382 78886413907857094) (.w4 104782262051604666 177121447219891102 456777191637721958 198514382832347490))) (.seq (.seq (.w4 196966489489348110 184589755230652930 308150393745248718 297005225617069026) (.w4 35823297980861510 151939271360483874 448051815528084230 114775336965315618)) (.seq (.w4 77630741527202222 64817273614961582 95213822341878534 260728792320510622) (.seq (.w4 196965780892750318 308150393695439362 82547431418303510 184580349584151234) (.w4 260765312702157794 463806124568683273 257480568551703302 271708605650239490)))))) (.seq (.seq (.seq (.seq (.w4 164456211336738150 253401809992363986 119139066601343890 105063569571253882) (.w4 79167261858534902 260719042681057762 180923197416092342 308157270338507930)) (.seq (.w4 120124456575635950 160376378921126186 179091587194756430 84069405735457918) (.w4 458889005700551126 78323618541810090 82545382422677706 84843451928218114))) (.seq (.seq (.w4 187264708410283225 164174418494042094 166010125411005102 385704261828811234) (.w4 78040498873510806 160797582088278622 456485043601867626 76319765727403)) (.seq (.w4 277861245994739026 231021215533075130 70383821324890 76773706543203646) (.seq (.w4 164738171654702318 433829709601124618 179091574414446558 104920736034656818) (.w4 78605797887510722 456487449097210038 76221036931343 46092955960685942))))) (.seq (.seq (.seq (.w4 215685932690901126 431725377546165814 171347920024709390 177120510828945114) (.w4 106612274659931490 78885786829916758 119991827873859790 102248304441366030)) (.seq (.w4 175289046557856738 472671762064802666 46058726122525718 37367158292034910) (.w4 78044342684292350 95645797346644854 79174812358872374 444251984672393394))) (.seq (.seq (.w4 198654626675241434 30756142771933754 17808757718061582 107181378350330542) (.w4 75387432804122 190217098902318394 433829078320354578 17804230880988758)) (.seq (.w4 179092815626049146 81048485797659 370639264770492374 207664510180989702) (.seq (.w4 191905948687472338 198516620560110854 17804230882300474 456487448731648026) (.w4 111995273115506499 0 0 0))))))))
def a13 : List (Nat × Nat) := [(2671,89727048072493041594123396356259324046),(1326,2832499567445828106547385578293978473936986170),(128,169499725737736525952508518401405162433766194234021432421721178157),(234,3434595186478409738582357749555217720666169364),(3193,27118342426613616957304354537994111962744874510570397664387088),(2726,1427379735225839805497929962050502269646225439),(1727,16070943755677104863941009696249282138635623401277439516868639),(775,72845344639119877303574666),(3183,41474993157334929238537428097100697928599073136665),(3245,328066433491065333187321216979061422112812),(602,4605431952256234031481685785774771621730541702),(3358,20189288621453320580180060219707997823322932387857),(2388,5537414768603028584298428041134086),(1974,1020130602565997399281182679193),(554,10345920455935610909168523577736478968151855493805869250215953),(1933,11751997378387022592404161235642540477571979435086849127948305),(1990,792038947096947880441283003372313801520396394334675128935370079805457),(1488,734743300460229944707553989952067802521696945924249643984015774130193),(795,73443700890463274527172914673777549370)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 89864650957991377 209455984876786214 441706988937480326 480832809540062318) (.w4 434388648055474766 166004229315309618 82548595083517494 472672320082481678)) (.seq (.w4 428058784653226670 193594462633693838 45952218347929602 191900566900114446) (.w4 363124759102607 191615518516248578 296755814616896850 6828064295426822))) (.seq (.seq (.w4 358181138661522 76773238692456242 339646025757693254 354597608862713658) (.w4 189790281997161102 339645566196192542 320540450940585750 20766976482148918)) (.seq (.w4 407374914278981638 167126706216576142 189790286396983430 165442778223285534) (.w4 369687602932166534 171353615205866665 634725598954538 136726472155006258)))) (.seq (.seq (.seq (.w4 44267289823877158 191900665798798306 191623090625647186 147849561347369955) (.w4 171353615286603482 163326995585106958 46091529627406495 367792058818701886)) (.seq (.w4 163751287068101506 163900867773932470 208504931931722202 139122368229873438) (.w4 78606326309915602 63267460438503402 149687493831760642 140957934445204694))) (.seq (.seq (.w4 449025346886767226 177127129384162782 456487813947535238 90005796451813127) (.w4 17381584632091510 63272780689805814 444240298001236462 208368206097625070)) (.seq (.w4 191623090684768134 376509897809270014 163612963237463254 375144612261728458) (.seq (.w4 79166531974801850 128145402305251514 294917904492471554 202464524661757770) (.w4 173464668923433614 447242484501255746 63835628830533045 779577427952410)))))) (.seq (.seq (.seq (.seq (.w4 333350904206917634 167130846370138390 84234261328398470 161644197380960422) (.w4 115024905505278526 258186399293968262 376544329237991958 376583941718480090)) (.seq (.w4 187675839590767785 376548241844285530 35401201536403898 46519312773612566) (.w4 456907071449008546 161501278120776242 81844860411644414 184582947655454298))) (.seq (.seq (.w4 115905016262986303 177128568184318122 301963231559485310 468444736478054486) (.w4 166852657134507218 152493172603948778 79448702399089862 92256273414163026)) (.seq (.w4 447202206559056494 187402718594404554 90006634067596866 20762724643311374) (.seq (.w4 333336743381894698 12182724163994394 165019599644065814 456487775264903662) (.w4 364727525717999963 160652033291297162 162349383706423778 226670393172371594))))) (.seq (.seq (.seq (.w4 410884362289748194 220325551747766 158546503850996738 160797582138743526) (.w4 81846904839148018 131943618022277306 400610955118452774 333336743364989534)) (.seq (.w4 218403328434705018 166144970905294037 440582669556060806 139262143588018618) (.w4 165440944363214910 90006552431105602 129269880761290510 333336743384909354))) (.seq (.seq (.w4 187647094743831122 143345497890955134 93241002075950698 251010303534375758) (.w4 289573096762054714 90006634032333146 6548238212206350 165024877726729522)) (.seq (.w4 166857582159172826 128147339408647398 205834527592224002 200486283807363686) (.seq (.w4 129273393987392082 128146197279703387 129280618191458518 135606632563414494) (.w4 129130744444203694 78605995784605910 435525397213416070 198656000746524430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 184555323583959538 161358302813160558 165163625656062786 431578429555805782) (.w4 78603156618415858 280434192406484182 329255356167293462 208227472896890138)) (.seq (.w4 161643067876126762 137478632688914242 243277975043779457 323389431732311318) (.w4 238490444074789473 205828578925414422 160376142719037470 323350150188970022))) (.seq (.seq (.w4 165020823316269214 187678481018852878 173463079888424714 457619592538337966) (.w4 72833559558956846 125052616978564638 187401412700344322 76070972612351194)) (.seq (.w4 144229977693688986 225082149765321945 225145331722421030 419760517779108369) (.seq (.w4 14005912075307718 171347975825199810 415819082298888770 58341592573354118) (.w4 212697843958038 352907685493538818 161501930978481882 103095104350392890))))) (.seq (.seq (.seq (.w4 302661683213439626 312060967185220782 230880019498341806 316167547318637014) (.w4 4856149915149266 10768129686437902 415821594544635906 189931101229621474)) (.seq (.w4 164175208970130690 180921754432242118 187252909885822106 236766410529251738) (.w4 308853454097156094 162487389898217574 52143946003583438 25544264305935862))) (.seq (.seq (.w4 42157799115128846 13902755464939038 327712269049212965 48204391513396958) (.w4 313352427992711170 161502042650122542 55099214322800142 376368911212807342)) (.seq (.w4 156575204165752414 198524089744820426 456486460955235854 209771651022360931) (.seq (.w4 202314458287116234 166004499757862870 187396383264806522 167268826412160218) (.w4 175297778248132398 103096221199830402 489559821225137174 443114398435708590)))))) (.seq (.seq (.seq (.seq (.w4 108301863553282886 15979767425077882 163475829226279798 456485189716872578) (.w4 90989193952277319 456491159808315742 140249500759269675 456495841469476486)) (.seq (.w4 198664827098673715 287852465625699806 142786645357958754 198664762674187870) (.w4 452157511960563074 76637028202648257 107036578903039590 127156808637942686))) (.seq (.seq (.w4 142361263181858994 426238427907166138 164179516668059638 121671916048026494) (.w4 287919380138366170 162776651469631253 168967426223051746 15979423830185114)) (.seq (.w4 302661683325375298 111829211459859118 106190045089565846 106471292337983790) (.seq (.w4 78610393502124234 450444279726148522 163472650942880266 197530027882384254) (.w4 197248303757330970 187394304439159298 302661683583194330 142781895203819530))))) (.seq (.seq (.seq (.w4 456487706569674058 435093495441830591 119278425252891798 199362097725509150) (.w4 106190281521310298 86064030097673738 162628346257279202 151366821751360898)) (.seq (.w4 287997652700171266 78888591429143238 126031797477124226 112100822001194086) (.w4 187252952823831630 119700843941142938 126003018009351322 460286549241433614))) (.seq (.seq (.w4 430593915541861154 220610984659063878 148412391012506886 444521755812891950) (.w4 108163187416175178 173463668471169478 197246367052010358 198512991220602350)) (.seq (.w4 202456887958115854 166988743029232238 166285699877113162 287882941389277314) (.seq (.w4 187256891592217818 80402319708463514 136175969090341174 261427240044533298) (.w4 79169542411980354 255090316264802482 183997934 0))))))))
def a14 : List (Nat × Nat) := [(795,601687684420595283659111541184603723374732),(3358,1262929743156202503563435397788946628370043050176519806993),(3041,37222562553570399963654288473128968209),(291,2596410892202742454688388330266629),(2466,794808284016699014893575413765),(2626,2297249009258554991658335065624616424953749509),(1063,686051293254054803638568510063437018505257),(2285,21270224070952330301675516347239759904),(123,4616560546617862891126790656048246676997283857),(449,318538527115787772774912272087854178902033),(1674,309829215204600302095219964297028483562439663724626058),(86,7012922516960946672079977918106531368157624035886626400248252769465925649),(3094,5172583967545536838840203837956253),(645,25944096274648670169386731854134312785431859724300),(976,1563317578122619639440118801359136528967344998244965154828),(2297,20771155050723648655233437064302403589),(960,313096501933004741148022661508630149865504),(1694,3163259379385517967897553789096425329595352624025412280324),(1024,3126662077468800451570402975076732246931270822326321086528),(1797,694217571883644833146307156429641045622856),(1599,673481395122358522132041965582),(2507,154166228412622368943870592213180648461404168366841885),(391,11551130122854648272679550480673688932023684693848420509786118),(1112,1569466269516918018056133857685766462662405668616394555518),(1078,18819119679275191906861595301269044797681806188573),(2122,2854842515467842278951143788476386720613744779),(3212,42540468506026166231058401241316319371),(2045,23386847565549924374879954934263158406889096151104),(1403,17500116998675974912642400194454388398635242551087967392362266545981980283347386779005653054250237962)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 144472750617073133 142791979787031770 302661683317640522 202455771297813030) (.w4 185566091516251006 161787627906567499 187400575168615394 106764088997252598)) (.seq (.w4 104642177462115434 118574965407156426 164176342794704074 119702961298411102) (.w4 175294204761671990 255972485332676442 113377324869955529 106190281296645410))) (.seq (.seq (.w4 106471769072152142 363597699978169118 163472650942886402 108160472951756410) (.w4 445761907540300954 173461705596409490 163474403461370074 129411279640532446)) (.seq (.w4 119702961298412046 426510621475932470 179061081220385038 119560140799152346) (.w4 185564867727268970 119702961336555130 173463586686934123 363636148563807554)))) (.seq (.seq (.seq (.w4 450433606467006229 121672487299519458 187256577654068378 162633263999951258) (.w4 116332811338363566 278463090197730218 493226594841203918 118575171610026090)) (.seq (.w4 106471769400740942 104640721506338994 234552770486935518 121672547440595938) (.w4 187256577654068378 162633263999951258 426517901506316802 119702961423455866))) (.seq (.seq (.w4 116612327633433262 92828968823886302 78326496184699302 395408882225056710) (.w4 463674312137052170 209771943288837338 147005076265438718 106471769088266154)) (.seq (.w4 196967125217646090 16683055397800830 363604537667556214 119702961373654874) (.seq (.w4 370882773050790414 199367247396801638 125752792125082082 125790188386586702) (.w4 126738577251176537 395410222273467938 480272397878626482 493220259764450170)))))) (.seq (.seq (.seq (.seq (.w4 92960734112981098 164174585944410538 16683055397802534 168964591272137590) (.w4 173461705475958878 255937301281845014 234581366390723798 108303216110412013)) (.seq (.w4 175289050918621714 302661683334950746 119702961373647418 296576231211864770) (.w4 162766210434795670 168964591272137882 480304223916433647 226389931756294245))) (.seq (.seq (.w4 296618913459277834 199641420920586738 168962512766044438 302661683334945898) (.w4 162625326926467642 272932985876321494 168958307637857282 363599933656601410)) (.seq (.w4 179101469902574454 142925024910054606 119702961423454166 187256891322600834) (.seq (.w4 103518601148703130 339676166903860555 66083490159208242 63825832161509378) (.w4 487419538104059462 175292259117901610 129414298929141262 85923069449899399))))) (.seq (.seq (.seq (.w4 298613620732004574 72845104583355297 76324167288786 63825832161519090) (.w4 166990748838200902 16713086142690755 156020736630137649 179057907476139574)) (.seq (.w4 217514807231322194 304777036495133558 366133732064691830 76633510603991790) (.w4 15978637852348986 317047757777080974 168965772513842433 162630730051555858))) (.seq (.seq (.w4 341368611509673107 251824385592591154 322223635799936686 433688997986505642) (.w4 146864149817007250 433554986288875714 196973490325624334 287288252951893202)) (.seq (.w4 488153018627732054 322788742179532414 189227409619882630 774466369691130) (.seq (.w4 333350903977672706 257344675922782546 167268852181046426 196967163840239114) (.w4 167131060984025550 143064735754159686 203971659845539030 460432698462508462))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160806885001311007 164463972331490222 460430241897585186 6545863073276374) (.w4 165441928001159170 167126255146570190 204039252584105542 173465180023889041)) (.seq (.w4 290418741618711699 219072080644211042 179091647361384882 75515783666008082) (.w4 433546851722662486 363039534880725030 458184944480885622 348819293019513302))) (.seq (.seq (.w4 386687422771036162 187394304414266082 160375416867855506 167131060984025586) (.w4 257387612598371910 81135486519415933 130675224060310422 160661517372036066)) (.seq (.w4 187678480936281298 235394438150696854 458184944508151886 187393741773545942) (.seq (.w4 164182080779124738 15978637847630430 129268763938984590 168955477183076007) (.w4 129832731868168375 164172769223188782 179062391130101214 6417860261907374))))) (.seq (.seq (.seq (.w4 6518410819214670 189934541518604370 4017295704265986 369378922611839682) (.w4 6544304229777834 342635420527429074 45254685428351090 164454964788953542)) (.seq (.w4 28358606217882214 189229793306411426 168962937714054474 185568097271619886) (.w4 76070959727056086 257344615759025830 173459442028188218 187779482432767558))) (.seq (.seq (.w4 384992396632602170 162770565363204098 78885778287964842 211321408371364418) (.w4 372191603394549370 4016097367496202 456488054634386114 105206291439202987)) (.seq (.w4 192045921606893658 75653742576735966 776553735193954 15129750458662926) (.seq (.w4 11472285010309926 4015951337427514 3308711860965962 237325933104005306) (.w4 464088918100345470 492604857320802 360745838413545910 243265919313709086)))))) (.seq (.seq (.seq (.seq (.w4 191901426193605754 15418316488774914 4015951340968630 240627301600137802) (.w4 365850311494144993 191907271482085954 15978633487265454 184577338426724814)) (.seq (.w4 460996798552442438 164451950567162162 160375833759255470 6544394182401358) (.w4 192182995475433078 47785387556148486 433546598281556783 158684857887431586))) (.seq (.seq (.w4 23578934733771930 251006133243417154 166295410683621214 195138491167220486) (.w4 192188140706272702 164176059235641350 45253220842148366 20758979423178722)) (.seq (.w4 4015925462762802 164735006429615482 105206737158517422 238908996827943490) (.seq (.w4 234792606879257858 187263454163043130 365819083882168506 164177571092175542) (.w4 238937193267925626 109004318339575345 498244295528862 195137993316304878))))) (.seq (.seq (.seq (.w4 468740264719090094 56506430389692178 187256521818840738 135747391526080286) (.w4 160792703075029590 263958053678552590 187674821708812786 187722555832860858)) (.seq (.w4 56507864668779305 136169234599313862 45252112739405586 78324383385288819) (.w4 164174139312244922 11484163920343726 184582509540083694 79451039027633926))) (.seq (.seq (.w4 433555540456050302 187256324277604814 196968233584503170 143073493252509762) (.w4 166426115249738298 78887804429513390 129834282631633910 109709341159394926)) (.seq (.w4 167131885754323358 143063692457216270 299388292516221498 145602683658515958) (.seq (.w4 129834282631628994 209352092848427178 81563810706560578 164174646123901526) (.w4 486045498732425902 166428142558187594 132229306514478910 196448226))))))))
def a15 : List (Nat × Nat) := [(2583,2297255820224063086193538328931023817686908974),(850,348488193978101162711804111809750980165696),(2428,21923951980538469664976241954850828088035332448287),(865,2620617987563215424234918423431594718683267102),(2121,735043978073578892566543753870556741591056),(3440,179608140259050751492896501043626910616153557003788319),(118,23097932854995948913173898461234585617),(1079,89395775644817904887859369576576278662),(3271,12698222894883987712192597876820748395098725933085),(45,3033181772904128360242557164579088496708386824),(2123,42041723972170746951053680540961087627),(113,2297255820223393647825003327624385613414129695),(3242,12856981856389763529453324453342721954050912969722938947534879),(109,390667255137752993834862403351762897723406),(1333,3163251153598453645878742265296281895119447993943203242001),(28,17677869537727723803260022894661514266453068395164268474138655),(897,135710631105851196758433931),(1040,1551065845064358183267023215048464738231532633704423088159),(2127,122131537361823435347000139006599382237555635383841660101395829446901158510624),(1498,113996532552397234042820959821365082212496917501525565446006839684333469827104)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203302330795630377 150804533263798902 166003851171270962 299421397029040606) (.w4 143073493305987598 483515050999744650 28223877408690746 166988240588444826)) (.seq (.w4 177092083764891310 309705854899399302 284649174590358550 187252656382870814) (.w4 171353615289352994 83415153286059 158124291430095786 76913898580812094))) (.seq (.seq (.w4 56517807644415130 483509106938811594 196967125036370862 166989065097516610) (.w4 105249503326797939 51441328335683697 4051359053451834 418496375945108877)) (.seq (.w4 76926083709478982 167130700341249606 427525663894865158 198662898830485889) (.w4 391088226616939066 15974033922534125 185566847436788546 82302485213046)))) (.seq (.seq (.seq (.w4 160376378940522610 168956735758210626 440871175489749107 322652492815085174) (.w4 161641899505025358 386713158099866254 51441328335685225 56520251704541186)) (.seq (.w4 8663461583753822 189367292114707482 38780115790697806 56547017633241774) (.w4 106763139813027781 126736507076939662 198654265832967690 236062998351252158))) (.seq (.seq (.w4 158554471249818134 391188849162129378 451147850209276590 209747875462580514) (.w4 78605797943880846 202454826495315570 456917485636654558 129974951072041570)) (.seq (.w4 498541124258303618 449169739325442638 453248949286149214 456485000692174206) (.seq (.w4 78323245264965403 456489433390061054 139271992022177279 450714205385723450) (.w4 196965072222752370 139271992022177279 382739570352787002 498603747866119774)))))) (.seq (.seq (.seq (.seq (.w4 88456198039475301 109858681652982806 30052532715328426 469189324920919010) (.w4 21463788074903425 469151025571398486 21467988231919938 354875300004299798)) (.seq (.w4 90289556510419146 139272975775117398 110412070831983202 78604277526629470) (.w4 130115774460792350 161501175009447554 448609980824098314 179091411143952674))) (.seq (.seq (.w4 454236473688790086 456488054561904142 77770534380670591 36529833045987886) (.w4 177121481647655894 110138868331251906 483516794793953662 129273419815520434)) (.seq (.w4 458597089613525470 120406494179964762 30053499082706298 448606209631130234) (.seq (.w4 160798591442821530 136025739707222306 204188842232589166 85364689215228977) (.w4 246657740656418518 211605258587809994 370779314908894810 128153730472292786))))) (.seq (.seq (.seq (.w4 110270474361047882 78604728497147510 78182069299120306 121399203093350590) (.w4 451147851085057394 160796731721986574 82267124474909166 96902809741365022)) (.seq (.w4 367362987563363182 372330103104539094 138701018953223982 93242844568684938) (.w4 79178007790029234 153206313541120474 198515155890409434 294919549498627598))) (.seq (.seq (.w4 391228964346475022 160795189790185857 28219827403000191 180079382513779946) (.w4 391462215232033791 27656731253217410 71972976001038 433129767564027030)) (.seq (.w4 165019754015692090 21755835967189678 165723291262461026 133918121902676522) (.seq (.w4 95637550909565286 160803719605199002 334047277089893502 167271553692272470) (.w4 30052283629244194 187816126259729378 93102687002235250 78745032152387450))))))) (.seq (.seq (.seq (.seq (.seq (.w4 128143869074804450 372466773084801210 79026515754948106 390168465041207226) (.w4 44273435928106394 207949269798848278 351850188970186 389743718175540882)) (.seq (.w4 62000745883435626 334047277088053342 372473910231402326 133071399497838626) (.w4 184585683592480946 337005917061976686 158265028826436242 29207824339633386))) (.seq (.seq (.w4 162490666781054158 456484541093058058 776365028314915 241444792763753858) (.w4 44268273210562326 293619931996423958 207949734492574974 294927637107905346)) (.seq (.w4 165443345291347682 162482781220836562 224408049091805898 167275741264676694) (.seq (.w4 187396761251022614 299843337560625562 205553434865771534 191905660736189478) (.w4 334052658939756698 53129971708265162 66083099172996978 405122709967045438))))) (.seq (.seq (.seq (.w4 358535630200190378 205976304460568338 27516474678777894 59322670260748306) (.w4 29204976642630670 204423325741941450 339670605066839055 191620788628172874)) (.seq (.w4 224407276140176398 324788886546876246 490270780980799641 16547794059466106) (.w4 239899042618090014 330813467373808766 136314451634759018 224415836015761174))) (.seq (.seq (.w4 46796784750233530 165442013543465674 158265028847407762 157139137442022634) (.w4 158546499549725502 194581188148568474 83084345682678 63825801892138786)) (.seq (.w4 180918932632835290 136348678319051982 237085525507120121 386964362286143854) (.seq (.w4 48064040628857298 29204976642622214 219489495667082583 332252874277332194) (.w4 359796241575774309 204432783556548450 379534712987387114 44273521821558041)))))) (.seq (.seq (.seq (.seq (.w4 400757984872802291 445377184370858202 384706764155454014 22588377619043906) (.w4 434950683128705006 187816126336275714 198656924235273238 32838765245833406)) (.seq (.w4 317434824511525402 333483459461318550 75653231205746758 184577239629630810) (.w4 389644494738096134 204428660387944650 194153285978761914 44271769455498582))) (.seq (.seq (.w4 33425787009831906 51441010178852030 48061854482372842 187816126005056138) (.w4 19111073485886486 46525398619981745 389641217685527562 315644961317266186)) (.seq (.w4 46515855202657629 42264139304737802 416373270238921646 400753668440653978) (.seq (.w4 196259112620070014 315611525244977914 20056571739449302 211121265246230) (.w4 75367220744754442 445369646992918614 193309256198461478 195273847214511878))))) (.seq (.seq (.seq (.w4 179089804874027630 46796518420054202 69596734591534414 48061854482372842) (.w4 187816126005056138 294921469369455638 205557466847490734 339707060494345442)) (.seq (.w4 339670510293950653 62558704820884690 180919508012173142 294955687373903066) (.w4 224412202295043533 166986496664995670 180923772974072638 317438697667925198))) (.seq (.seq (.w4 108582857097552058 104922638979107502 168955966876358526 78192999990887162) (.w4 442268246546382862 65797076161474730 434959517994390442 164739868167968002)) (.seq (.w4 492940618606258754 19075777423021374 339678928404157870 187537550258149610) (.seq (.w4 29204976642625938 62559241777517538 180919508012173142 302660807163319514) (.w4 456487139614986610 212959567188339 434950678854828674 206009564685870362))))))))
def a16 : List (Nat × Nat) := [(747,85405474835384452927683610504650293279),(3037,85405718298581841723887147281948082207),(2778,42041723984551356269727096816394092622),(28,189339092359318672715547020597429532603043864996208656),(2747,5731480734288602297253012406619139752379809823),(2844,10345889760373693198649118099001208726714203502708950491717648),(2310,257440593512541709192768731696182028084804394395295749),(401,519993663822731736308386049312366541627423),(2571,631425893080060183438475632785),(3187,2821350558302301227709302244721775641497272392),(3220,321263943373392518395304982438587648786508),(900,2620643851515566199123570999794507798713294924),(3202,139337334710153796897710219),(966,344404972113922586188398104650384455901260),(1407,2631794224114831510694338858998385973876842572),(152,174243348791177092963817336190786431475757),(688,5132034005432093629435913242787916),(2779,2821350555976030513393397135583594719073648716),(607,588074396307464256625959715083765710700684),(1358,104501592804640653011935878974007561384135769290425996930923896846),(2772,46953572596087481686304087626412657565670268330014),(1496,58987088775854927590463064434729672718),(1477,7626502962010944530548241771913230),(2307,1739021062025847345753457416313719593171339382671179454263160123793423),(968,5213205733808036014070390170648621),(341,699662752907771874033080674115475187703855),(2360,2256105835216199384259539735208568435021317596705060151340),(2696,2832368885889039252455502081407081120138649607),(2556,23202765913203009596695152374696920827409092583471),(1794,154696111004784163228151602492807420990280290676452707335282016261),(2413,151404699750999476628837482607068992852262251972126220262662569990),(1116,5213205733808036014070391244439624),(1463,11601895934319724100822301126290493986837366882308)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191655122547709661 253404249629340137 156433628998998998 78885761036128122) (.w4 429885061288626374 139449597440889486 138989722367499865 157842142208266294)) (.seq (.w4 46628590973299046 171353185653163118 163893742344014494 156150963207381402) (.w4 161645593449925250 209775675741871935 128005506876644386 138523762503518850))) (.seq (.seq (.w4 157560667201410594 95950709834059482 138527224290416965 138877765497984546) (.w4 430318101489982665 139121397573554830 156715443227004814 139731072421267666)) (.seq (.w4 168116459626242769 90145576318571551 198374633499864386 141655900614627790) (.w4 90143570481811387 163616029754987182 133785092988572314 20763901668561614)))) (.seq (.seq (.seq (.w4 318562485315635958 79167227500759978 292103502583765990 86486319856950770) (.w4 41452325111009958 199642215386514546 196971351465727522 198373520821260842)) (.seq (.w4 161219721508886206 169351298567047866 430732205075279414 251293530856164090) (.w4 199642215533188594 131946560313169442 198373520820081134 310679102951431143))) (.seq (.seq (.w4 393866383164506634 169378179294234786 168253271714365454 63966509196848050) (.w4 168539599942517566 162353825084150442 80438039653069250 198656013704043494)) (.seq (.w4 205271697888318018 163612224480941774 105065455065174730 79167871669702550) (.seq (.w4 93381748177046106 66077678878786066 92818764016320514 161505182250246054) (.w4 132088384428247738 456488097422841378 398080205845725715 398117241307076134)))))) (.seq (.seq (.seq (.seq (.w4 141665289630718741 168545291024275066 198938523797360278 134480724002935506) (.w4 98875031727878830 90289844288563594 167970761515800058 131379654450025134)) (.seq (.w4 145738395927382506 78605093514186694 92959527051790514 285066628166519374) (.w4 161217741678121682 199642215533057542 204852650751366690 456486972107855326))) (.seq (.seq (.w4 416267236431007403 47921761467570285 70375187087922 214555922397464046) (.w4 191901366008486722 371443042875802662 245482995158551118 191895859627235282)) (.seq (.w4 168537289347605139 401179372570881006 169520669430187998 78323244860252570) (.seq (.w4 464368469025566754 397799662840784082 75224198577718974 205412139016983886) (.w4 75083456535144114 161789885867340462 373169597394522778 196971351434537862))))) (.seq (.seq (.seq (.w4 169240856432153146 64539972349047470 167271321874148111 393718194040544090) (.w4 71032340031026 41448051765620158 205271487530996234 46514837554897983)) (.seq (.w4 46553870081008194 41593041336081237 246260537985143338 308572078224777809) (.w4 158968162319804642 167696798541753222 143351287489691778 196967163844959070))) (.seq (.seq (.w4 139121839867630138 64529489273754174 456491279965685878 228071179700968807) (.w4 167550546213932374 60737475629748722 264802663166580814 431010965492664678)) (.seq (.w4 46796784750233622 339810667936023478 56649165108093914 169660393039667890) (.seq (.w4 168116940929045042 192042206447080830 164317282022525854 391994998668069734) (.w4 168221301261406598 169388354256450706 242284553489686798 331793673433979558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 80856141783573746 196264412704350538 161778264853252290 263544100512279410) (.w4 59885925224358070 75434706011622 44263909644510650 104643216860058206)) (.seq (.w4 76214390243528562 302660115655099550 312513393423225354 189227409472689490) (.w4 169664198511761102 129975032729899730 139168122490654374 36804208281857969))) (.seq (.seq (.w4 410888232044532382 489143927799751026 163893050921520114 76213831840240078) (.w4 135887158204371670 129834475661631898 139159201813565038 211040800941609629)) (.seq (.w4 94936427670738790 263251879297886502 431013688466941334 102392555244425910) (.seq (.w4 139123961874549614 190071834390635186 205131153678996738 76214390273413826) (.w4 135887158204371670 129834475661631898 162486440508460654 342491924725871278))))) (.seq (.seq (.seq (.w4 447479961940328450 445931823792467518 133491915107930346 166003009658359502) (.w4 209219464271702314 165441163289892662 76214390273545738 135887158204371670)) (.seq (.w4 129834475661631898 456487053682740846 80820768247667 447479961720659742) (.w4 198656056752156222 41593105463054906 166004882047308442 152352404994863098))) (.seq (.seq (.w4 209076854167374018 415082749986543114 168115884126438178 141946468178932098) (.w4 133352844066621642 432138862829310574 198657023059629882 169523417921295062)) (.seq (.w4 74951265037300398 410888214748277706 192048137934279338 205420509905622350) (.seq (.w4 144331450607670986 76210619236822850 135745454467519130 302661017563107926) (.w4 169663008764006970 74943478253588134 425662876717884790 166144970971353802)))))) (.seq (.seq (.seq (.seq (.w4 303401109202998982 167421490987473065 161780691728008478 167447540211192370) (.w4 52426988597872729 165024955402622426 91974781244092450 65937521383772822)) (.seq (.w4 46797042448278462 167547982118453962 39759601347531446 163609273757270726) (.w4 143491127337889602 169668278672756698 192042567261688434 200064436594480386))) (.seq (.seq (.w4 303408771618902718 322927035530678117 221382011720322 165025629795190802) (.w4 78606777470488438 92819210470230194 397799559821593182 192042567249371826)) (.seq (.w4 72591452210730 205131157958894966 162628074699600558 302950674531682482) (.seq (.w4 23306775637594706 75085745697783818 269735471786697406 142924084182328762) (.w4 41170841544364010 166145606531482738 168820722764027438 312516829291162666))))) (.seq (.seq (.seq (.w4 191901825569854162 189227413734627018 167597095141578446 211893463719031445) (.w4 208508943597776262 131946233875214538 456488106011726474 104645364422053543)) (.seq (.w4 449025372589723778 198657023016251730 156151435703202478 456487002258354494) (.w4 412715633445870691 148656921757295118 166991826862411890 79169559918481162))) (.seq (.seq (.w4 456485752369787218 412715328503189807 230743834663264782 87340786462823946) (.w4 104651879730186842 162487493070751922 175829865891040638 256782099529401918)) (.seq (.w4 451978446052329078 214744153737467398 386259029721027653 187542970500059406) (.seq (.w4 190071074231223774 67062433265030430 182611716829120371 198370638774736082) (.w4 25545776342932291 485057218962981714 5573906994246 0))))))))
def a17 : List (Nat × Nat) := [(1361,172881721471543964390217365695432673845254),(990,42540468506031908739409063367859585158),(2164,3126669581368957194344896829613142245037229483427223929009),(679,3568425520126806319309896351366746472716886064),(1999,4503229779538407672572418943148056),(672,732330194082288847256793007522485571248262),(681,145080507314753108868063385),(1478,1765521016367480969),(986,145080544100153216701407392),(992,145382738787682711490011341),(1287,370267096106767363112588500207894161252364),(933,402625803198557505269373044292009362992616681400385552),(938,4564059681721288356359093724094480),(2957,89466709383558201579413545),(378,14061443561460012014472741073067861656805772718080361196732421),(379,10953045943668159701081218719252508),(2212,10466020490111083265044497333166085),(2755,5152048990365588159635987531931653),(2319,2942559823366373035330427466257878857991164317940542734341),(330,3568519425098501082958859017197109494835109894),(1121,79758852358302317411122830736497418374),(964,404099176715301727275054174871510007565622776506679312),(1190,2832517265285824408578633160589534691168845840),(937,3114220278132079662545413588074319530216561398896269541455),(1056,344406966361633788739921479351328224411786),(1816,39050251060172498125226604807056343119),(686,4594503449243652057331914680380910827566481548),(3156,42041622594782328602649297831230275722),(1525,1557168883165464925968917094539217145253058438365091987484),(476,212295599586960772490973333143157781395465205728887333193374703621),(1744,5664733687725365741424082985965411630013947929),(1297,852693066877862503571432431195958393420883407553219970591655949598725)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 153626756229960773 198374585990189454 136167885973033530 47641784245392662) (.w4 52856369665343782 59045099564239014 245518594987852010 171353555303864018)) (.seq (.w4 136167886002787010 104079833083187907 258333330099607202 496739762320252714) (.w4 290563696741651178 198516281237110970 104924163556054542 78887337359379030))) (.seq (.seq (.w4 456486199011772606 82545666099157179 71424629954777834 170511939124659414) (.w4 249605819170890526 198516281237115146 312794082377274894 78745032207961394)) (.seq (.w4 205412139014238138 249647050823504366 21884741727092773 249601610405319418) (.w4 38915442699347218 166991826719408170 189227323782665734 50460658371461230)))) (.seq (.seq (.seq (.w4 350226649802707566 163893798551880530 29917404344661799 261245374882710634) (.w4 160944637456753454 82551507343975158 43573411776107242 203582027662690442)) (.seq (.w4 222730774261470878 198515323394656798 205269992751174202 198374504620434106) (.w4 130257263581137830 86907802167085802 189093934655801522 136168448650056962))) (.seq (.seq (.w4 439501922642629170 290557868321613945 91167615231789354 334604501748226069) (.w4 364580805403279362 121530525766587342 95211692248076842 93102785738770846)) (.seq (.w4 189093934656325826 205415909823026434 76914753272615518 52153557105738966) (.seq (.w4 10916022505635842 160798849141780658 212761437921017966 462818462497835973) (.w4 431718423935923046 172624719377928786 331939019379902238 78325426690663614)))))) (.seq (.seq (.seq (.seq (.w4 141937010541791406 78745032205865046 167131542181588922 394985063366985278) (.w4 397799800279868090 36808124498162350 172339675345263006 383587332548792850)) (.seq (.w4 233977489865770598 58197174351112806 316307507269666278 172479094278000618) (.w4 78745032161695646 163894579949416378 163468132624568794 394981090433238590))) (.seq (.seq (.w4 205415909823032362 29072584643352479 431719867110197034 383584923161793106) (.w4 55522715395758566 173327869982212098 39904388836430666 97607940169860210)) (.seq (.w4 98308337705357814 189093934656325826 165441824714462466 76914753377863066) (.seq (.w4 3882421022688470 97650563464241850 171915878284472301 171071655031544962) (.w4 160798355118164634 205415909823032282 381893397349470702 233273927051979818))))) (.seq (.seq (.seq (.w4 456483759470610038 274791168339778199 374014911476079746 161780717209988562) (.w4 93109988425144006 78745032155531814 160798355205599162 165443186357764206)) (.seq (.w4 165160371212191130 54264872947388970 170094992386233110 239471328369513230) (.w4 140528785230468806 189093934656850130 55533079249097986 290558358097308310))) (.seq (.seq (.w4 312789186131068314 161779519050684110 242673107638617662 212738090519048298) (.w4 78886203497058858 78182065049241790 163472367484350394 160801447555437038)) (.seq (.w4 165583923846119534 161779282980711014 107607155740476990 46237781984482270) (.seq (.w4 166283298909529910 274799217056743430 185426986035511614 171211198385818258) (.w4 205270564005294294 78887418956812862 79307999328143550 160798355205599162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 394981476955656798 205415909823032362 190637862757184174 71425467464362598) (.w4 14717639595327490 161779111067451814 312789186131072710 46067998578775758)) (.seq (.w4 638676713407530 174315093998633822 444242918030907274 412715968337095046) (.w4 143486024872301410 175716108258192286 93101050598207646 78745032149111082))) (.seq (.seq (.w4 167131542181588922 312789186351803354 381861353697384142 381932627820347710) (.w4 70728557566699397 437910057439790194 164315954810522014 78745032155540522)) (.seq (.w4 205412139014238138 163468132624568794 96480737752614462 381932065243990738) (.seq (.w4 431713901649138453 64116115909451446 72007582426330 95497693895267086) (.w4 160798355182520978 397806564714415514 186976022076129390 91133000956097198))))) (.seq (.seq (.seq (.w4 165020608858108010 178807432397127686 174447061026938498 205129826698466026) (.w4 3876055689407530 163468132661797562 333867422048916674 331939813853692234)) (.seq (.w4 21884741986877442 3875188106138174 333870213880029882 331969565341583134) (.w4 383586645443675757 71990146041462 56229675702494426 170365674020701739))) (.seq (.seq (.w4 171643104662295275 140528785230465718 171678482221697234 481958434545019789) (.w4 170365248812290814 55525975407406186 76070959726801566 78888290787070610)) (.seq (.w4 78182065011624126 394985535828864954 205415909823032362 161779282662593730) (.seq (.w4 338133387578290862 53701451779748550 10916022307587530 189226567659106482) (.w4 205415909823025626 276584682976380314 206678037549483514 14859472622780422)))))) (.seq (.seq (.seq (.seq (.w4 174022246057183346 173321140054070046 173745615708951334 186972667506262326) (.w4 205129826395171802 140528785230474282 189093934656850130 205415909823026434)) (.seq (.w4 216913371265959322 58202070397158882 379218800903521766 55808317612429918) (.w4 214146023978599987 205412139014230590 34138613226647622 241722561529195698))) (.seq (.seq (.w4 9924125769667926 195133551972255058 58487466625269770 67634157881198202) (.w4 397800775237174730 77055387790021214 195426179950412834 67624365367044810)) (.seq (.w4 66923027256781866 195419866348487714 58197075636464718 399027741272638798) (.seq (.w4 195134363768267022 58487466625531914 52153034409838210 50319946415800322) (.w4 205126931569510274 77055387790022346 57497558568962191 198377496883728990))))) (.seq (.seq (.seq (.w4 17957293871174818 168679336553416090 205411760983051282 434637946265081534) (.w4 160798848997720574 438089265202627995 397808720920384693 233805846773965210)) (.seq (.w4 348958810974257210 446361140033159178 4292985169453910 181908385743049722) (.w4 302668108624500230 198409676109321918 506374506092933 6544506148814850))) (.seq (.seq (.w4 161219687028169206 188353067108204570 45258490784067206 390903147896315382) (.w4 72776248656646 6549312279227838 342911926381511274 318711920437697286)) (.seq (.w4 4292985508016202 181063939339255834 198375191571017114 109995583887839730) (.seq (.w4 163892131742813230 397799525401433806 109753987426488850 34279111135535605) (.w4 69067543097443614 0 0 0))))))))
def a18 : List (Nat × Nat) := [(1332,380153842645780036565318557567110459632443744980180997),(1200,208991785166381487290589151334977541404108430019844218624982368261),(328,21269798120536056389974167435790655499),(1328,172879062447575596782083315851110610247684),(2358,1272640747248536940882222497803),(394,11602052055868005648990836755474582560146676891659),(1210,495228005464954235476848771096),(77,21103462022433382743082138554863853572),(399,33233965677035174086055531852813443076),(396,166073913813073874777204765089089861124113),(1343,5172509683284571227882705830608900),(413,702364075427208340693036088609215183323140),(547,1405117108797430752743177555577966277500805124),(1175,106390194929469984315400224),(1320,594273485620746871096966971456),(1256,370267262260311412042789013005664533028875),(358,673468700737174285471522627598),(3112,72541969265364931373957137),(1325,105559559364672),(1409,348482544495370991226255008328953708806169),(779,596745436137253757971497156633),(490,8835232962877152636039333223119748727960810878611804315607869782682042374)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 220051238578094333 53550921453339222 479141030379717970 211129855311882) (.w4 6966714424688642 166000067237314766 389220173635850834 205130685513274654)) (.seq (.w4 37370723413857998 920486670045658 327827418232329134 52143546809260422) (.w4 6966507821531554 161641925452169402 392883084905456075 454521006728085562))) (.seq (.seq (.w4 164317269130292506 312794842469831130 195414622496331470 193444311618098622) (.w4 26529847994286082 160797500701480638 919743627728138 184731639555074891)) (.seq (.w4 181070678016328938 187960385790741490 50601425635185962 30340798100476482) (.w4 3875188300387518 78888136255811654 79026515754944702 204855949312602042)))) (.seq (.seq (.seq (.w4 388977164169318914 451984420482122305 352150830651782 6966713979568142) (.w4 50596061224698042 3875175194759654 389962326587806210 451984420482122305)) (.seq (.w4 352150830651782 6966713979568142 456486993580458170 2055483467934627) (.w4 393016185991139906 410747254280622554 389918947418116610 220084499111023806))) (.seq (.seq (.w4 29630767215481829 204849116023292722 109711586344938538 187959865822087082) (.w4 204855554200251210 393021305784536111 187958263653804958 397800762335243082)) (.seq (.w4 389948423927174410 2046163323532749 186835765550584386 160383487108262954) (.seq (.w4 305864497373851034 266495941360432310 193444032362386878 53550921428968546) (.w4 333901918070572370 352094994892430 70375187349518 6685251894182082)))))) (.seq (.seq (.seq (.seq (.w4 110554934453665978 166005612230160394 445649768935660226 308993732168454762) (.w4 205412628655444394 156435501885362750 140530962778753218 79307999304420130)) (.seq (.w4 242000505744461370 429885044108627682 186835074225607118 163325883304710630) (.w4 37371496172688610 36108921815766090 456488295175891786 66787998050585379))) (.seq (.seq (.w4 188242139489699602 147849836232769742 50599699344195754 160795640785215994) (.w4 140954378166272110 78324503451472042 410747254280620206 161226932810094090)) (.seq (.w4 188100637497299458 182748769116947506 100316896513295386 100276394672854237) (.w4 389954647548560422 204844348520862941 21886567402734439 184723423109121154)))) (.seq (.seq (.seq (.w4 188239764547509486 147853796201533826 149820633667019342 37789143085946082) (.w4 189516297524941346 78745032213073422 79307999304421546 242000505744461370)) (.seq (.w4 397800212590300898 16964165339648486 441288088127475098 389913754830307786) (.w4 78324713830556154 410747254280620206 37829451495441822 387661602801385673))) (.seq (.seq (.w4 260577403329511482 167271317568689386 160092756330877402 160383487031838914) (.w4 187956459913031066 330673149702149822 161365844763415986 63692490252295014)) (.seq (.w4 166574248661811258 276763829398082794 157705785701642930 160798642945332938) (.seq (.w4 126599154354028654 86907802167085654 134059842994507894 160383487031314610) (.w4 397800212590308762 186560982029243206 204849150277136638 337981268475753134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179234940236138258 164317282263446194 3875188300387518 78887225722744902) (.w4 410747254280620222 204849150277127578 195140033480929163 70384096708554)) (.seq (.w4 63692086581069666 50595245324702270 451945290351969954 21047760254604734) (.w4 70379546935858 390478177990803470 50601395759685238 21013444674651810))) (.seq (.seq (.w4 296464139905075142 69560125467203006 327714747145717842 274369668450428306) (.w4 66504212477973734 188097476799304338 306035212504600694 186833935867909342)) (.seq (.w4 156435501885369386 78324713752824002 79307999328143534 429885069879217874) (.w4 919744006656462 204843932006420982 441287357983036598 389913754830307786)))) (.seq (.seq (.seq (.w4 40614620859052718 164463151844758658 478026194532112230 179243564530477466) (.w4 288455941492511974 440451436706472442 17803784212386998 926693031870946)) (.seq (.w4 164317286350787074 397800212590301670 78463548500939226 78745032150683150) (.w4 133491893632305574 160383487032101066 162249070618815898 116327915997957633))) (.seq (.seq (.w4 184723530903260546 163608616593589414 198657233509493538 78885945745280526) (.w4 79307999328143550 109435932207689658 186843474966025398 456488294958443562)) (.seq (.w4 340374283626785571 433836439872418142 388511581271432998 2040884713422854) (.seq (.w4 164317282305905638 160804720345028110 78887852755452014 79307999328143550) (.w4 204855949312602042 41918518057962534 390906635289700981 330949136641097786)))))) (.seq (.seq (.seq (.seq (.w4 449832629879767042 351356205807112738 351400254927742226 11340855055692981) (.w4 164321740194387322 434820610172851722 78745032209667338 79307999328144202)) (.seq (.w4 78182065005075950 160797500480368570 162205364942744986 1478235552028350) (.w4 456598320481510590 188386884295790986 351356953167208446 70383790260510))) (.seq (.seq (.w4 16128295839793350 205407642418353178 410754499664089662 434808588534747610) (.w4 204848364416079114 157991764665537718 288165756518993302 397800212558454218)) (.seq (.w4 412686295439977882 203447453561198114 280573422673800846 147143833743463950) (.seq (.w4 166424500268240794 78886564365929834 203485154916501694 188389105795804049) (.w4 374577758217113994 143349183217079322 2045991590245530 198515241848995894))))) (.seq (.seq (.seq (.w4 78886564491760830 78182065011624126 204855949312602042 443217594432556070) (.w4 419341075848039914 166002386625961258 179239381392102530 14144463334342974)) (.seq (.w4 397800212558454782 78886564297781318 79450600796129470 78322849914751182) (.w4 410747254280620206 70817741999142 177258924571295930 3875201005588994))) (.seq (.seq (.w4 456483321234264538 179237843804127555 11334893729296970 198655979338412662) (.w4 78886616031368382 79307999328143550 186560075826409402 6544295664222250)) (.seq (.w4 162205364842594478 160792698707711678 1526858765238302 430315477482280065) (.seq (.w4 288450044563238954 388511306421047710 1491185138873498 41869434999734446) (.w4 161219807459085350 160804720345028110 1278830122250 0))))))))
def a19 : List (Nat × Nat) := [(3404,304926235355694111767791932488139323613189),(2162,5537293435063529499316273524334600),(2792,45364063591824331949233201496658747400),(217,554657587432961776323999899665),(472,34064063854891080810824229342758969355),(1152,554657587432961763678005370891),(100,45361528144537581347598413202523824139),(2047,1753358999821168323863227186166174316200156132182138757134),(1445,191583958773904224244143009998387681243662852583145606),(2788,314460648034523096603447894027),(297,114901158229422790485571082994326419652646495434056590832669857245914814619659)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147145762214970533 79450600774764738 410747254280620238 456488294956471214) (.w4 181062075427357863 166011586484187078 39768728195891906 186835078329205358)) (.seq (.w4 78323515458006058 79307999328143534 204855949312602042 340422730709406218) (.w4 455405259096273393 41460631679341797 188383031888392106 435666375269753954))) (.seq (.seq (.w4 205268923577733742 186835078291068622 78886989472803882 101685861215570110) (.w4 79450600774240434 204855949563594958 313823345441706506 382459048966954373)) (.seq (.w4 313779755776810510 330944975131186306 211464887666318 6544497381146626) (.w4 204854566541656122 160376151304121386 235811237988892782 393999896531241258)))) (.seq (.seq (.seq (.w4 186830366629899218 394739721956437034 43282517964958653 452265556305577074) (.w4 392740006666773678 147144246158627390 79450600774764738 471265224410073294)) (.seq (.w4 78182065097608210 397800212787965882 315862094846564030 167272142359439218) (.w4 306183281619045118 478028011480363318 181073165202955902 108734091627801498))) (.seq (.seq (.w4 41869946407293926 397800212590432830 78885945745282314 79450600796129470) (.w4 78322849914751182 161219687426623662 162205365223363034 346954372419622590)) (.seq (.w4 116050233408953290 43568008949083314 9783323532395722 355291795838664942) (.seq (.w4 163331492685490862 440447313952715998 490835122920690258 473375543589156114) (.w4 205412628655453338 106614430787637822 101685238444396630 269585079232696218)))))) (.seq (.seq (.seq (.seq (.w4 177263773733816542 471265224443499010 429885044108628498 160382507879968154) (.w4 279689918934357694 14847811821963238 397800762171662334 384465417393082830)) (.seq (.w4 205271887010138105 412686037921633982 263825219125972750 10490240801512746) (.w4 211559619957226 384430086698376974 189516297556791782 78745032150682534))) (.seq (.seq (.w4 429885044108626342 186833390598427086 384473564911572670 182748039207269541) (.w4 262694899349001030 121955250990290050 456631914371420718 188383530213126710)) (.seq (.w4 205411468893822758 147144246158627390 140528785230467422 78605797888035026) (.w4 188241860449601718 188096145111200850 242003061341887450 397800212590300898)))) (.seq (.seq (.seq (.w4 150102314909372902 160383487031314610 209818341682916762 173605268978211373) (.w4 40784156929754234 116327911555150321 125340835087495854 82548745542382066)) (.seq (.w4 182759059723981638 163608573778140794 161637497345223342 181059665853624574) (.w4 471263854357324286 186835073996100582 78886564124896298 140529485317605566))) (.seq (.seq (.w4 79876751725365458 160383487031314610 177271401595343334 456487010800964098) (.w4 338412376978535507 212938101038026 67488923547805498 409478035557516298)) (.seq (.w4 276201034071875198 93104112947900766 115055480297294806 202458232285237882) (.seq (.w4 242003520971936994 150101451400875746 452406405204740274 78605798014785382) (.w4 79026515754944694 397800212558458974 79450600847126598 78745032201013454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 456488295187951546 122521727127953067 466052199479445590 166987343028365114) (.w4 164317269170919110 302206924933770282 11197016603956978 166844784272147706)) (.seq (.w4 121108764253696230 273669790773485574 91413716826259566 2045772487135466) (.w4 202458232265183190 134059843088356578 452406405271721482 78605798014785382))) (.seq (.seq (.w4 79026515754944694 147145818336604254 173600359827048642 181067207814493162) (.w4 189503940924736294 471264438721647166 162205364879823378 79450600851578350)) (.seq (.w4 79871550540810446 160383487031314610 397800212590432730 152397446433942938) (.w4 206673008093765497 11197016603951526 288454923499406934 173604341226214630)))) (.seq (.seq (.seq (.w4 188385557208970218 435659468847657530 28372500444025882 471264438299460434) (.w4 198655979226862098 434808588755866814 156434208813159690 101685861214521538)) (.seq (.w4 128143903435591578 79168911049427130 78322849914751174 161219687426623662) (.w4 162205365223363034 313881062656120510 158685673737754258 40603991778989130))) (.seq (.seq (.w4 313955231084515626 136171261851668749 154605875624873330 121144146206199894) (.w4 74526025712086389 27375733091410802 75789296029466630 241018697914584434)) (.seq (.w4 467606483659330374 205271886848012942 397800212590432830 78887853016420826) (.seq (.w4 101685861215570110 115057185328138418 78605797888035026 204855949563594934) (.w4 384403536274985594 441283638146176842 143355591072617498 188109923367072250)))))) (.seq (.seq (.seq (.seq (.w4 164316019246177242 104925581147308142 140530962778753218 79876751725365458) (.w4 78324503451472346 410747254280620206 161226932810094090 164458006619165614)) (.seq (.w4 456483321425499878 473382527357989867 162484748577879122 189515167969514046) (.w4 177271401594957754 41874421645775362 315862094846558714 283802250012329006))) (.seq (.seq (.w4 384007762587490594 338695453753410314 205279523287535574 147153183974561294) (.w4 101685861214521538 269585079232696218 429885044108626142 166434614992376270)) (.seq (.w4 204848883979059822 37938182887613851 284642994136093218 101547623364109278) (.w4 29907929919196158 186548084494111718 189516297521673194 78324503451472042)))) (.seq (.seq (.seq (.w4 410747254280620206 161226932810094090 164458006619165614 390736723188061930) (.w4 205407698203904082 43735087336724158 188242139850678901 116047488896930170)) (.seq (.w4 150102314909374154 160383487031314610 21606303455194522 101583533645960218) (.w4 76324023112937 188237819078062598 164317282195670298 78607670790395070))) (.seq (.seq (.w4 78888136216348854 79307999328143550 204855949312602042 355481641960019126) (.w4 167278584620593841 101547838107232118 3875295344796542 134059843031216198)) (.seq (.w4 160383487031314610 397800212590308762 41875701508411878 2041237330007170) (.seq (.w4 186559526088147794 162205364941427738 167276616431670974 166005822905202286) (.w4 44262771521683458 143073407426437694 101547090786456806 108054503240827494))))))))
def a20 : List (Nat × Nat) := [(2418,26014479831133516720980492550523879313258527670122966245539851),(3235,44032465154315052248610499019283476417568171950214),(1987,156560616569570735927279620),(1490,22016366368016925367407444449333117106614201098251),(289,39097800591462145960949848928234087365113410969644),(3348,40047537127976841494031277153860067339),(1962,1477501569734973773578120235841926990130361140192271867908),(297,4888615372067485538459455913598987),(2790,40047537128000113943383276805291122699),(3322,4888615372067485533944861169950731),(310,149737368890176493634666791877913918685196),(767,1371977258742353952587804912873820500286309038325891206936292185789614678078401707490085074577986118903231349249416462347)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 397800212558449661 147143438592966766 140528785230467422 160383487032363218) (.w4 164456705258106266 467605942244153066 392733430924247098 108065137584969406)) (.seq (.w4 44275381605569769 186834030523788550 156435501885369386 79168911049689282) (.w4 410747254280620230 405584187948996286 74381190742214733 37648620375187930))) (.seq (.seq (.w4 307586885544383594 144473940580048770 210766764929004194 455369438777776106) (.w4 17815277550111742 186835078291068086 106614431007583274 78745032209666134)) (.seq (.w4 79450600796130050 78463548616673486 269585070642499282 429885044108626142) (.w4 410747266915307982 164456834093093806 184719231411361510 206299904474035178)))) (.seq (.seq (.seq (.w4 181072245681236645 166009314552911082 186835078289371790 78887852787969066) (.w4 140529485329008830 79876751725365458 160383487031314610 166434614991983078)) (.seq (.w4 184719231411360322 206254128674452458 206432962521142190 209779631394460485) (.w4 441290411470029258 102813801445790746 179243573527917722 206255790776063722))) (.seq (.seq (.w4 41874421890487426 397800212558451322 78745032201014182 177271401594957754) (.w4 41918518075003394 474088705972572997 104925581112841406 160383487031838914)) (.seq (.w4 474395890553925018 6546236751029801 347565502221988514 160804720345027134) (.seq (.w4 126599154354028654 86907802167087454 78182065013721310 429885078469414810) (.w4 50601378771177934 342311478412903258 184717955764126318 261572019033944714)))))) (.seq (.seq (.seq (.seq (.w4 215405157724394310 2046872046219358 474361174566568794 283379895738511590) (.w4 198655979340509346 3875188300387518 78745032152386134 78323515475953886)) (.seq (.w4 79307999328143534 133491902222503482 160383487032101066 204849150277135770) (.w4 167277316509119150 387637041111178006 165029211661338378 136174333009146234))) (.seq (.seq (.w4 40889877687112778 335030583966368922 635120498582890 7107245309624342) (.w4 173599891608502478 162481492941154450 160804720345028298 78326195848151150)) (.seq (.w4 78745032207960238 429885078469414810 50601378771177934 406485114518176618) (.w4 116888009702841638 98736223857085414 257491830113118510 156434603918953814)))) (.seq (.seq (.seq (.w4 101685487552366786 90004142998361982 198523496752952598 99155253700531390) (.w4 78182065005075950 410747266914529210 205130844573209998 165020488640566974)) (.seq (.w4 107184789822151407 318995074767066726 164314726492745170 103937476456164394) (.w4 334859404912822570 188243535390639810 193873292757640042 205130844573209998))) (.seq (.seq (.w4 86907802167088842 165020767843714462 478019017845180926 79307999328153978) (.w4 186835074019569734 99155253700537386 78182065005075950 410747266914529210)) (.seq (.w4 449838114972047038 389073771036478438 456482982121644818 107185897644798451) (.seq (.w4 188388447641870410 184721619460763090 190639255406981618 66077086159675626) (.w4 70375192724786 478161533315654982 205268145890855422 189516297375520266))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78745032209664598 30752685341084070 478019915463070694 186547603549139174) (.w4 78322849914751746 211323074844100782 79307999328153542 198663499824967610)) (.seq (.w4 456494183396349118 151511764071789847 475346504198328074 182752621566039270) (.w4 438622786071635254 478160914972225598 165028146393847670 490835591053907522))) (.seq (.seq (.w4 198655979379176722 434808588755866814 156434603976234250 115057185328662722) (.w4 79168911050213586 179230129917987014 269585684922826810 429885044108626142)) (.seq (.w4 187967450710348238 188214477103503038 368102171506448814 221296055104706) (.w4 6544497389666306 173612953006322778 397800212558452430 78886564124889562)))) (.seq (.seq (.seq (.w4 410747254280620222 2046163250644382 305448796043024062 184731394681670138) (.w4 343763188965119210 66076252955673998 3875295363669330 429885061289020722)) (.seq (.w4 30752685628920270 204849318048892274 189509292434861098 470138513063187835) (.w4 164314288711736958 78885946016470206 179241726682925246 468587212388406974))) (.seq (.seq (.w4 190775483045320810 27374972694364334 335729280619315386 181060731011933458) (.w4 215405158046042470 179242460876583006 186548084156989498 187956459862559490)) (.seq (.w4 269587609059525798 132928995264892626 78885752445667530 78745010662213830) (.seq (.w4 189507922189299642 186833935829767878 160798832153406506 233167377363145995) (.w4 82546224392118025 173613133397437658 164315954735546826 198522762375804146)))))) (.seq (.seq (.seq (.seq (.w4 397800762335237646 439289215731569846 404131437023403274 160651974364311806) (.w4 162493759226848854 202465430645576254 186835078322924954 233137342810232510)) (.seq (.w4 327709051964424386 50600987737789038 456488312161775690 439314567799811291) (.w4 16963770166088518 338275994773164534 179230113071169702 6832882972306650))) (.seq (.seq (.w4 476898980178624522 164317282053198446 186835078322924954 189789410417776318) (.w4 189516301845730582 404036075469608654 25131891667836693 318570688703173202)) (.seq (.w4 188240546105854130 403295743491778146 122518041817712918 186843479260988250) (.w4 204848712553540650 160658424301859502 61151192608349030 25124049313401814)))) (.seq (.seq (.seq (.w4 72771932074026 408641062448215314 162636631263871834 173613133397429658) (.w4 164315954735546826 410754499664089574 434955012587329214 403988504556016906)) (.seq (.w4 94941224255853750 403285822041295830 165027858879154370 30200017807152258) (.w4 441286133948683238 186562004438954214 186835078520574526 434954115132757694))) (.seq (.seq (.w4 456494372375434506 68616065032959135 334050068697125418 469723386894686142) (.w4 35817963716675746 10064171628438006 59040400776955378 211129855312106)) (.seq (.w4 6968440710037506 389209723768864974 233142187524957886 473938493542564714) (.seq (.w4 205130625253846234 189789410197444286 192042159225771286 50636580117098570) (.w4 182752621871830245 419334409890896046 390565866 0))))))))
def a21 : List (Nat × Nat) := [(2881,22016489054783787807800591108331994614593184997387),(3370,4543754985570816263107706775789579),(2517,46406780804254570449951610679336370405585397088304),(14,37222440643701840788436402728549359627),(601,1440713444115469331498059855766010899364676092318640865284),(1346,67707225028437714218917899),(1656,82211125058279148234088453),(359,72543814218995479695532049),(2979,1442483862697419414926554943542020179297573996474489339956472287076357)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 419376461754478221 249321758683239497 214567098024800042 267903144229142782) (.w4 8234167468359966 70375187349518 6685251894184978 233845986720022714)) (.seq (.w4 160797500484032198 191901365902710034 166428348661444682 143355303151079986) (.w4 204849115917390822 394281821813713962 188241387985241106 314913919339926602))) (.seq (.seq (.w4 83530824368724526 29067701025322122 143355754257646430 410747374306276238) (.w4 403283816242681358 78323605988128018 78886259277901858 397800762335244250)) (.seq (.w4 44267688274014894 383157943340704966 471118744543761434 81839049366639846) (.w4 233840329838888090 420594896961213254 478017269491774770 186834030357196834)))) (.seq (.seq (.seq (.w4 189789410417776318 189516301845730582 456482586840995534 105907358825746719) (.w4 464365891986862066 270113657938185818 78605476135111946 105918663482476722)) (.seq (.w4 163186211107181186 219320365294070 52289386602233858 30329841589749194) (.w4 327854423918973458 476902571078530222 440442675131388498 410747279803094726))) (.seq (.seq (.w4 204849116055279114 190071769937030186 205412147833148750 154227033608360498) (.w4 464377784782238357 179244170252455514 162763818132116034 165026583270598414)) (.seq (.w4 397800762335237830 77204014346240118 36672739687071746 163612907403416706) (.seq (.w4 473661451248802370 205129263802299530 104652738653787470 397800212809189554) (.w4 197107759812645914 154192399420699774 189516301713998330 472434494953952974)))))) (.seq (.seq (.seq (.seq (.w4 472390849333376077 398231152412661218 474509673081931954 204849116023296286) (.w4 189516301816638506 456482586840995534 181071112208552223 348959515084657638)) (.seq (.w4 164311561111802478 189796642963002558 50601395745009738 37226296208425467) (.w4 188101230373963630 439601200876690794 164459140575466414 134057038360412978))) (.seq (.seq (.w4 82549965299321766 78885752445670630 467464865420477366 72771851192502) (.w4 161224557919548594 189931032483802522 189516301844026650 143346824970573518)) (.seq (.w4 441282886680510586 186830559999374490 17808306842053674 161362094618555054) (.w4 84515320876042582 447899455503013098 236650544507063198 164457052985691498)))) (.seq (.seq (.seq (.w4 349105084701804182 129422674352219234 202455943008957406 198657023247455946) (.w4 205419638029881818 143346824970572410 441287327676694650 204855554200253594)) (.seq (.w4 173578766157025854 164464719926333198 228216087635235970 447347337462485586) (.w4 164317277644720478 186833390365650330 204848939780615210 7961221248168622))) (.seq (.seq (.w4 70980802780642 205126493496737806 161221044427232970 14813233932997906) (.w4 217369491049089054 165156054984360262 236664640350794390 164458045284489994)) (.seq (.w4 350657925910692478 146874298861159666 467180551537232798 399915969565373326) (.seq (.w4 441282525885170122 109005559596651546 198522762340275174 397800762335237646) (.w4 205412147833147866 17808985303224954 188389916776238107 158685884100580482))))))) (.seq (.seq (.seq (.seq (.seq (.w4 188238798255752454 412022150522940262 21748977953210370 389219988740575854) (.w4 28369000089724606 410754499664089662 189931032448669374 456482170332582522)) (.seq (.w4 136177760372172243 79178922695526678 186835078234059058 108301210659133118) (.w4 157982608186127022 237776615149900430 60306656148791958 70392366826034))) (.seq (.seq (.w4 233835536625107138 205278123138679654 186552448185603790 264628799832790042) (.w4 45106607990704210 114926399381641718 443123340201498478 205128035454754606)) (.seq (.w4 189931032483795430 161642084353643806 340660616140357750 205412147833146394) (.w4 454231787724149942 478020941927748158 186842169202510806 7297096119293630)))) (.seq (.seq (.seq (.w4 39064671052301381 14848004737669894 44835041452294146 161642861755172638) (.w4 44860746730242166 188380871374737761 424959030090466554 48920865066652802)) (.seq (.w4 397800212558451282 340660616190045594 50595670550842394 204849682982449226) (.w4 269596554244362862 140107199831542602 114634178294515890 115618889781943502))) (.seq (.seq (.w4 269165362077049726 29626832749264898 454230465220125798 161219807476388462) (.w4 397800212590439834 191901365902578138 340660616140362250 205412147833146394)) (.seq (.w4 50595670550845118 144470266987655854 429890885615291258 99293551546796874) (.seq (.w4 78885752502945974 114634186917873850 115618889781943502 269165362077049726) (.w4 29636616519750574 327717891160475278 181062083753223498 164317282055693778)))))) (.seq (.seq (.seq (.seq (.w4 186835078520574438 189789410417776318 189516301845730586 17808985303226062) (.w4 7297095850332682 320814006093679577 463249750246623858 463286068507914170)) (.seq (.w4 440450277114579569 188244931389721203 474642477754820982 133502867376245362) (.w4 93100745648181146 78885786805405898 78745045021952198 265501519032955758))) (.seq (.seq (.w4 75224447622127890 351863048306882 211037674173040270 372190289134163814) (.w4 205131067742958834 410747279803094730 204849116055279114 190071774258998314)) (.seq (.w4 205412147833148754 186560982029239710 456482586800632062 146866980114571539) (.seq (.w4 78334965892712958 449037544615779594 198522762340283570 397800762335237646) (.w4 188214910895198842 287461957258126602 205129925571195538 198657023247455946))))) (.seq (.seq (.seq (.w4 122524123529155774 455534614598062606 78886615749306801 403285822369509338) (.w4 162625473049342426 7261422161431962 198522762337391166 434961347677983934)) (.seq (.w4 186549085047035146 7297095850328570 106753669346701253 279155305750015170) (.w4 198657022942720658 122524123529155774 456485348609306854 430312281961442499))) (.seq (.seq (.w4 173604770870146322 78745032201013846 140528768050071974 410755478816491730) (.w4 120548141181940398 279863765001901130 30617719381005546 279866028655842222)) (.seq (.w4 19916083393135746 188382765344688218 373451849531195398 261843907468931226) (.seq (.w4 241023199053158246 202455943318808914 288449215648176886 140529893377904338) (.w4 288479507965612382 0 0 0))))))))
def a22 : List (Nat × Nat) := [(3371,2687558337941204311842732776317302108395282437),(126,67707225028437716903338001),(142,30967506255520971527280106374807041593349400281093),(774,67707225028437715494051857),(2420,2687544722658315886803084392416408965323300869),(3279,104090266949563018315721371697117099574650123971953016407779966988),(3315,23295369903299206199524155743390946877051696824454),(1661,180195103736152982344216107528332416039718167775293587383161815048),(3291,35261414560307103634506751306858438231834096812049),(3236,2687544725815374593848871125784488858377101317),(51,67707225028437714688745489),(2864,22016366368016925347201805566449732885221000593413),(1988,830084096076611381704865646341750778558494139370645712820288210192855589145993242),(2049,232988899198596795215726145297558010236409400929357285306223472657448025064613049619703242419057984710029379214122313155514070107749842537525448160391004165)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 78604303283462149 78463561455700178 429882660402170062 162625473147380614) (.w4 173613133397429658 7252917731000778 166422623467277338 189790307874309534)) (.seq (.w4 205412628640903242 198522762337391166 397800762335237646 49054089981833902) (.w4 173608116515578554 71147836403553998 408316286334861702 327712307606521630))) (.seq (.seq (.w4 61473362440033618 372183185292602729 478028363437246658 186835074225607230) (.w4 456487045340403390 133353363783462231 409207529924794306 205418826278439222)) (.seq (.w4 186835078322924954 163893768394970814 188213695419452418 82977336054845854) (.w4 165029258781860786 198522762359287150 179232492254336526 397800212558066842)))) (.seq (.seq (.seq (.w4 461944394889499198 339250862165922414 456488105902803254 281125420377870519) (.w4 474646725045322026 173604646145557678 288313262819447410 205420952511787582)) (.seq (.w4 473798224312208386 79307999350297138 440442872657152598 78886616082745662) (.w4 410746953632909502 397800212590436330 456488295210488518 166846584090694103))) (.seq (.seq (.w4 409475728987457110 283802894257565042 259745601365812550 435666375054930270) (.w4 202455943045910538 253400388667118038 147144555330613834 79448711015108906)) (.seq (.w4 79307969205962930 150531862846965934 108162822529946174 287468459864821422) (.seq (.w4 456488295210488518 75226324304695767 36382700457107742 70584796107047138) (.w4 409481467063764554 94930947227987306 158686373756603334 79457670599482406)))))) (.seq (.seq (.seq (.seq (.w4 441707757635176626 79311753133240654 429897246449283122 108161722820793866) (.w4 434954368433065646 164323552670591330 456494183396349118 452969785012300131)) (.seq (.w4 81559906481156178 160663218354728294 198522762378551274 169108232157992462) (.w4 456487045160710218 259594118004380119 78889811189502038 431022158502899746))) (.seq (.seq (.w4 259639412493063694 263532594155433189 165156681683369986 425807015593051790) (.w4 144470981454145202 192044225082626006 189224042104558870 205411400114449750)) (.seq (.w4 179234351946870170 397800212558066842 57072764699349566 440444221247132906) (.w4 430273430837202330 158685884410830630 412441562819269230 397800762335237646)))) (.seq (.seq (.seq (.w4 200493013083861678 184721696678161790 108161679835729282 473798224594145990) (.w4 164323157553910322 280854939566970558 345445231254121826 198522762378290602)) (.seq (.w4 108168899700135438 204848712334644482 408925272166740654 440448511958919466) (.w4 280990992029125290 79591123841790494 127158736728427478 140249200096643266))) (.seq (.seq (.w4 198522762310399130 434954368535827646 473841869799364286 435236861479558957) (.w4 198522762568076146 189224853928744462 204849115946227406 408961887592197162)) (.seq (.w4 14673119075576797 205133103631761410 173572009898481342 245802960491983598) (.seq (.w4 93101102185518586 7964950351906994 56787926992629794 440450328747650394) (.w4 409199244701666702 82970550119634050 205414419641993486 198522762337391166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 162634307693647374 434954368266080818 165020956862780638 202465433830797998) (.w4 122098419510096102 204856688055095890 444347162508988978 283388373993065882)) (.seq (.w4 456485344315512510 122520352580733611 329961314674651366 163753816670930518) (.w4 126459164052229614 90294555678411730 122524450161240358 96761178790235370))) (.seq (.seq (.w4 173605436575253326 412436202562199318 25546149853472358 492592113591866) (.w4 63403842723198114 191901426027401838 82977228728904626 122092702639655182)) (.seq (.w4 163892106313405662 164317286350788294 198657023247454694 434954368535827646) (.w4 108205875051042494 76774041814370373 122937977969120490 75224482013848446)))) (.seq (.seq (.seq (.w4 52426305698070530 205135242663102218 263965299326260938 189227413755335962) (.w4 108162452795365070 319127890975625774 53416454657224642 433544240280701910)) (.seq (.w4 30059834390556634 164317281991470294 204849116055279114 189227413728078890) (.w4 456486972109166286 350788196498179539 404833329044981846 7961424225703146))) (.seq (.seq (.w4 40041986771987662 164317269170913606 192042103460015146 163748563961451778) (.w4 186549905253533262 156159716298951682 103092961313764082 77477209429847990)) (.seq (.w4 81562294435779814 169098624512627902 16260112865767498 63407235799258294) (.seq (.w4 78334764262524371 179241524514467874 164312617691851834 81562337719161318) (.w4 169098624512627902 108162452795371594 204849150289056338 78896514535633582)))))) (.seq (.seq (.seq (.seq (.w4 97754342659271902 204849116023296838 456486976424193066 184720704743049947) (.w4 433547577470289010 179241524795214686 162634307693646398 204856688055093558)) (.seq (.w4 165018005952725454 311358834521605898 337419221762506754 122939945063352454) (.w4 430173872168439222 431010965516654574 403847140188958134 205271886729906906))) (.seq (.seq (.w4 186835078288183870 169098624293612586 205412139016990794 108162452795363826) (.w4 187956850734993966 264623263854302910 76782597089329154 123500897861178474)) (.seq (.w4 263958079486236358 186548037075014914 403391810079493122 97747822818034794) (.seq (.w4 107880754630296614 56789176578280430 169102356621231882 16261448586047562) (.w4 204849150330737846 37378119338329867 107880754630296682 169101106784832494))))) (.seq (.seq (.seq (.w4 205412139028918346 108162452820656590 430170522267190739 79169873346236114) (.w4 411728735924464402 164317281892642058 204849116055279114 209396129205922858)) (.seq (.w4 232582518750257457 78320655034688382 431021788963866818 198656000715587910) (.w4 397800212481383758 204856688055093558 16261448586040602 52428015268463826))) (.seq (.seq (.w4 53234306509114206 99717920039448118 303505309526078510 71015145741794) (.w4 393573990404521998 79168232478540102 404130822824079666 163468192795005926)) (.seq (.w4 161219807476520646 397800212590439834 189227353692901902 186548037034251982) (.seq (.w4 63408490004024322 416232746431132334 319697366164112226 71015145742770) (.w4 205126493496737806 263958122615609034 190079251777784118 21216672629593346))))))))
def a23 : List (Nat × Nat) := [(3090,8265042117729213161489),(383,87068977478886376082609822804883398715),(436,106994621071882792278007813),(2901,37222805942505593753384539084557123663),(2907,37222805942505593901008047763278790735),(2042,40047537128006162040951181449882239055),(1069,80090875314369415072699358461855219791),(2905,4543754985571258993973227701403727),(287,279805278663814595446382501893),(1746,130684048929054715657346191789616703635464),(682,4868332963978570238782350851571791),(768,67707225465339659397226521),(450,39881383628532442540314363423847866393),(372,39881383628527605508676667468893380633),(150,2636146020668770338246848348656897738216433767633761067033)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 187958216400639157 204845014348532594 173602443162976859 188237037434383162) (.w4 277185677068147042 404140503687563442 198522762340275174 205412138989590030)) (.seq (.w4 82976889284528398 186548037288792774 52430351652948994 497272614257366718) (.w4 183874866796498270 80437545809808146 103092699303184898 164323398288869554))) (.seq (.seq (.w4 397800212590432754 456488294977440054 198944596856837655 78885829817473434) (.w4 79179390807388122 443118512683027402 164322900059697994 162628230325808538)) (.seq (.w4 82976889284528398 16260113080062662 63407974533633206 204845014348532594) (.w4 398362757920830126 110560615786714814 405960959719714258 93104117228049690)))) (.seq (.seq (.seq (.w4 433544223108828466 160373118982362650 476902132702841082 410747323029985266) (.w4 184721099714926090 204849115946223926 497266807461588010 43846765304548702)) (.seq (.w4 398363536192253978 127159947964517158 393585539654027458 215680847741267910) (.w4 107458542377972554 52430351652956986 161219807460394762 162628230325808538))) (.seq (.seq (.w4 82976889284528398 161643257106076358 456485344336609742 144757185123485451) (.w4 199223121462366866 80853697872463162 303501731594043674 146874122766725082)) (.seq (.w4 215551624690469258 90155167166826674 162628230325808538 190068467203248590) (.seq (.w4 186833051104777474 63416607418166314 169101025044007222 204846715157295178) (.w4 403579416676250286 188107732817490902 143074597313912846 43418728929629414)))))) (.seq (.seq (.seq (.seq (.w4 166428348661174846 470849407191813806 161637501522085642 108162453185303238) (.w4 103104307832657598 462012241679291522 303503643067491197 476467078285300866)) (.seq (.w4 91551001043611634 425807015921780382 103385938490107570 166004220599012958) (.w4 198522762617493114 263958053677110798 205412139015145742 397800212528566906))) (.seq (.seq (.w4 16257711847322694 186560814568903154 462019920815655938 411034475677824601) (.w4 186843114183525526 108162452795370538 434954368224398346 144755393110054590)) (.seq (.w4 91693559772951126 43424256491203526 188238841034507282 121529245874066562) (.w4 226526421802881578 102400977912410334 179241524552610954 132226180020646730)))) (.seq (.seq (.seq (.w4 161637501503869562 198663499825746494 263956460266525198 82976889284528398) (.w4 456488295210488518 435374897300932363 100841479330930594 397800212616389202)) (.seq (.w4 456488294972331138 71014305999526183 233418869106346138 226522057902329838) (.w4 470277721372699226 78324292847209658 433548273313056954 476900337733807874))) (.seq (.seq (.w4 86204965130673862 78884395231284134 323639716896112658 39909697430432990) (.w4 459020616553791974 205130359018818398 162628230325808538 190068510007825590)) (.seq (.w4 189227413755335966 440450509137057486 434954368241305354 164315912140559550) (.seq (.w4 344284887036401342 187968043294073710 86204965498987542 198657229439436994) (.w4 205412139016983054 410888734434988554 160382507879958798 446820272073282110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 205412139221460537 344150905143497226 452554624608047698 86345071257520306) (.w4 411592520747136226 189227615856169478 184719166945957582 397800212481387934)) (.seq (.w4 456488294958436814 65236526985294235 20900949667420086 221072738943542) (.w4 107887291580486574 162628432155970570 190207929031791874 410888734498690230))) (.seq (.seq (.w4 169098581251535078 160382507879968842 312343678878159422 313217798008410394) (.w4 205412139029300262 213605416163910343 161781000734449405 305896708610530066)) (.seq (.w4 397800762352280446 205412139083960806 243876814084311350 167268848192394473) (.w4 313216690073180086 30057420602152166 39764609141379598 160372857297114242)))) (.seq (.seq (.seq (.w4 202465430592098878 186835078322924954 352619006340138 59602345653765782) (.w4 19916156341125710 166010504056733702 440443774822723994 169099393115031306)) (.seq (.w4 59229229142716490 218781349840360261 78606927465754610 142641853312216902) (.w4 59185849905394914 348538200241013126 166003816833823986 39770347457549946))) (.seq (.seq (.w4 440450509137057054 82970545620846346 205411258546063630 198657023247454782) (.w4 434954368535827646 456485344336615102 206823731448678711 329968196241917834)) (.seq (.w4 351859079844494 16269750622036402 440439702882551450 477325749861557346) (.seq (.w4 205271886869631598 108162453185303238 78463548616678434 189797038062251962) (.w4 9646378613937434 82974513993680178 123931935287776958 490835509346501234)))))) (.seq (.seq (.seq (.seq (.w4 169096588773106098 78886663079276618 190071769939511486 430314635254628626) (.w4 429885078469414810 397800212590439834 204858002311292234 179204258486749494)) (.seq (.w4 35824208730731758 123784369993484422 443399193144790470 335883457137684806) (.w4 46796948342648774 198655979485855746 434954368535827646 147144297613956278))) (.seq (.seq (.w4 140528785230465930 82977868436932818 456487032275807642 95352159118074759) (.w4 183874622048375622 443399193144790462 161219807362888006 108162453185303238)) (.seq (.w4 103939125638007382 78323064485382338 140539514137544878 410755478816491730) (.w4 165026844995687950 456484575554516242 71797090322751 14580905029997790)))) (.seq (.seq (.seq (.w4 163186210824588754 78887170116752070 410744892048607422 186560981930284734) (.w4 357833771267886082 14988561837524062 188378870028772110 442976224910708162)) (.seq (.w4 406253738846519422 83259665477481754 478028479613571666 198655979379037894) (.w4 434954368535827646 78745032164709558 429885078469414810 163472844432148790))) (.seq (.seq (.w4 456488312283275962 289427763811879231 473374903797490258 179234145742031854) (.w4 39065573308571778 14989970586664970 392173397225832870 406253330824626302)) (.seq (.w4 477325749958934990 312791608531423854 205412628655448966 169108232157991486) (.seq (.w4 104923098425012298 82977868436408514 440412551308586394 255664253003182438) (.w4 179234489339415534 319971672712348782 169108232157991486 320007557317865546))))))))
def a24 : List (Nat × Nat) := [(2830,304926234625455565816284700083098612924447),(2924,42014341551589130829668394),(3174,2609492114463114100463155639532520613974908973),(1517,6490846480831644696334814434164761),(589,67707225384255074895257625),(2273,40213690627478973739990715246584487961)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 456484575464465285 153763383430521735 277045166872923574 412725249971527358) (.w4 256074370555122910 182752926598369490 41448438047118566 204849116023296554)) (.seq (.w4 40924005495680042 477741854953516457 118856062440517046 78745032189481258) (.w4 430307256573692326 429885078469414810 397800212590439834 312789203314224410))) (.seq (.seq (.w4 490836578649320210 456495484771964606 188241495610789623 187958225209340214) (.w4 476619343771012854 164323612796332334 78887852698179082 78182065011624126)) (.seq (.w4 79307999328153542 165020767825506234 135614011587638554 478017639085839550) (.w4 394243650270729918 36676690863523054 188250970111939806 165017464725245266)))) (.seq (.seq (.seq (.w4 440452948544520654 445651319624242358 478017299486936986 128149216534140034) (.w4 242003125674379450 397800212590300898 154605016620667366 78886203443318066)) (.seq (.w4 429885044108626110 169099393323829558 40933355656523850 406101774454431425) (.w4 173611905067852670 78745032163267134 79307999328153542 186835078520582074))) (.seq (.seq (.w4 490836578649320490 40861450622146238 440438466254932258 434954368535827646) (.w4 184720485450323126 374679627326497670 93102777098644490 78323064485382338)) (.seq (.w4 45927042150631598 17100865775152078 177260007246336838 162766197542291590) (.seq (.w4 411171476565071082 40888005319400154 161229381168207734 169108232157992462) (.w4 108162452931686474 156432890277333974 79450600774764738 78605798050171086)))))) (.seq (.seq (.seq (.seq (.w4 164313549938428086 204853179081371034 166851517850825390 110556317336802534) (.w4 335739279637550154 212925201328070 315745008275357714 392165331507281922)) (.seq (.w4 319694750478434430 173611037415126194 118859077612017350 44405828089219622) (.w4 184728714682369622 78745032209671046 78463548616677354 429885069879217874))) (.seq (.seq (.w4 186834030571761050 477043157895687210 434954368362157690 108162452970998070) (.w4 179232470866102823 186834030318388378 114033816251995838 35823268099198022)) (.seq (.w4 186559680692159506 79307999304420354 241022713588685858 78605798010984058) (.w4 410744892048607414 394244401617901246 440439325240657050 41488626206192886)))) (.seq (.seq (.seq (.w4 91835894918093873 142782337458315186 115054161773661534 103235665840900694) (.w4 184728714682381566 78745032209671046 78463548616677354 429885069879217874)) (.seq (.w4 16260194685103514 211323517520261350 161499568743844150 397800212490553634) (.w4 456488295210488518 167281067211535615 151368638510079922 120407898595331870))) (.seq (.seq (.w4 183874621644018918 91411509539704230 188390569305113038 435659468979778806) (.w4 319972317117224570 160093666979679954 78604303263273258 78463561455700146)) (.seq (.w4 82977868436408494 186834030266750134 434954368547892266 46762443629074110) (.seq (.w4 179240120248762370 243973540847236286 163892479675277234 78182064990786190) (.w4 78745032213074218 142782337699884986 397800762335237350 74944139818021550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76773191397749970 93955611621266654 184721748158785854 163894863395758002) (.w4 181060748167287342 78745032180173398 429885044108626342 169098602817727898)) (.seq (.w4 204849116045578014 437631669391961130 124215430032067658 478026314959490510) (.w4 169108232157989154 167130764791714354 78886534172708146 204855949563594942))) (.seq (.seq (.w4 57070312479427467 46634272980678270 204848372879403982 159210545501252650) (.w4 228917408378196074 198514850969497874 78888247892448782 456486422325823678)) (.seq (.w4 135474347555983115 41311922684630238 478028479510426838 434954368535827646) (.w4 147146788746892314 140528785230467114 410755478816491730 204848428749108418)))) (.seq (.seq (.seq (.w4 29204434807009966 179243689257666694 212534334661434 166010057637691394) (.w4 475214614500291858 78182065027486534 161219807476658106 169108627491460286)) (.seq (.w4 163753812372828234 79029625247044238 268325355683944126 339812935705626494) (.w4 8522695021496446 633320859043930 59322670315405322 205135242621158986))) (.seq (.seq (.w4 64533238834730686 59362304394861902 62144201932087713 46377969569960490) (.w4 71796879066398 167130769281852662 48908006106662698 248764725946976234)) (.seq (.w4 48911381843612894 147145487350440826 433544240280701862 181063793297141722) (.seq (.w4 179233570294272654 397800762335237350 39623239178498734 281833862126048330) (.w4 177264602635514078 163612297369420606 311384027580277686 393587055695036418)))))) (.seq (.seq (.seq (.seq (.w4 205130359052374058 81559343919732238 434954368535827646 166006136196109646) (.w4 204845826093942422 79870421217966 393582202381994110 189227409472427718)) (.seq (.w4 466767215989462734 132236311779412274 198515241874566586 173604852463503630) (.w4 192041828706757678 411909695560160514 411870602885409289 78323043023915430))) (.seq (.seq (.w4 71296691593087170 173603847633703506 145593595646640930 189227413631865454) (.w4 161221061606968202 188249664642159806 79029625247044142 299105520459388606)) (.seq (.w4 420465060077970974 98586750232499422 184720704507556070 397936109730730822) (.seq (.w4 397800762335237834 160372337379054130 71796999656782 205412139029177718) (.w4 459019112115049006 430308244691815278 113091460433382522 124627317378451886))))) (.seq (.seq (.seq (.w4 104922187791403202 98734389777599394 179233570240793974 182752626008856074) (.w4 284328612463053070 187958950953562710 173604796526432030 192040003345786230)) (.seq (.w4 397800212596724994 147849831943574554 163937920479073354 76005932343193) (.w4 204855794877926826 64565292178018878 179231706224990621 187960020400146218))) (.seq (.seq (.w4 251577587096301946 140530292915903522 78605089269420202 78463557160208594) (.w4 429885061288364238 319690945160614450 35818839855273034 103939619494757394)) (.seq (.w4 198522762337391166 434954368535827646 204849158893540378 330247273633264302) (.seq (.w4 410285795082044166 396673629603047038 93101823795604094 191899944462127678) (.w4 136169788664780114 52004909506047362 23560910 0))))))))
def a25 : List (Nat × Nat) := [(2885,21376959401683658399480947618103045834593525825567),(2662,7849834796315231119665883704860768),(561,8265042161161063751705),(3487,2609492104160603099444096079895303897158492171),(293,2515214405026346439883727726444573),(962,4315539964842170951032215008347382517026865276),(2796,1550074673019106421293801381699504434623807513),(1145,37222440836829857752404335905137229849),(193,155351026459992874427998239),(179,4564543428350060065525224471881789215199140464934183315084165950405729154127453159618341767348229)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 211125583425497 27374290064052818 64388012980118630 186834030357058158) (.seq (.w4 192042159419233982 160797543471977730 4623083511152770 189222238517011881) (.w4 117833809712584398 433546452579585098 120403672366779690 132228605275386542))) (.seq (.w4 129412478164864618 397800762335236670 118435516511456863 431010965528059790) (.seq (.w4 412724004091268702 78323064498490990 166989185426591018 205412139015149066) (.w4 397800762335234326 163515707907183142 7951962367141021 482242751872213426)))) (.seq (.seq (.w4 133500823008523278 81842786264877258 209071597188223546 187264669434844986) (.seq (.w4 74954662299939502 417639384001881346 187956782183001695 218085402071605530) (.w4 11753382072887482 164175174327533986 440443035913229514 134629139741913774))) (.seq (.w4 95070572196990666 364688910860094086 382178286039435382 181063883513212942) (.seq (.w4 162763770958127710 160516266047766706 212598237644133350 82594642333290) (.w4 130257035979722298 131523535961393454 6827346989355642 78885752445667362))))) (.seq (.seq (.seq (.w4 165018843731271542 78461160650116686 433976417070287022 410755479149031442) (.seq (.w4 189650004189058310 187257608622380758 164176342697711310 407476448804679910) (.w4 83822130434743514 184721602125039894 210341119620788910 140400348580229062))) (.seq (.w4 93241418640066738 128991970618847930 62255099335346454 73818760760997266) (.seq (.w4 27514546483043850 463946982256607658 164176338563048958 177224050930025734) (.w4 256923880793905622 195420863966679698 12043829436290494 165161539422851718)))) (.seq (.seq (.w4 93102180140129794 210479319898460242 482239402662234290 166003026587750086) (.seq (.w4 432145773435627958 204427444953625274 205834854005019918 128990918341891894) (.w4 72833559356183182 119559247434814694 81851148527670402 205412078786647066))) (.seq (.w4 28358699578012334 232017975423474366 195132542930847510 171493790217349314) (.seq (.w4 119561433512610494 440440527629649158 189367219133295806 164176548845655310) (.w4 47780671507988574 102682429967009206 269165678934723906 169104671546474854)))))) (.seq (.seq (.seq (.seq (.w4 189367227673412234 204602593528977078 204568937985156701 179230477966181906) (.seq (.w4 161785798228512066 195560712289588486 90994784635819338 179240502294294966) (.w4 310405380505277014 76223628956075166 195560592073888926 209070549216073146))) (.seq (.w4 46801492123520594 232011485634037782 482520378491646638 311243208277043670) (.seq (.w4 352301160537594 430174576803123158 187961996267300658 164315911922980366) (.w4 204426980886648634 62564095155181242 62606928714601702 463941141126390413)))) (.seq (.seq (.w4 75938434197825022 160371748871145238 205834854005020338 24669346356990606) (.seq (.w4 310965216473711450 52579610655653902 327853955752465846 462266490779149958) (.w4 184721099679268942 205693618261136410 79176284553065134 160372865911172414))) (.seq (.w4 128992288329370482 30202825474290350 273108984036004342 140247314574543498) (.seq (.w4 200064441112670150 189235965290163390 161642015640458966 165021089718536518) (.w4 90568510489694918 209070836978879346 181064416309088062 465882656795995546))))) (.seq (.seq (.seq (.w4 464377780782969846 209070836988842982 424547593815528134 103096268654186066) (.seq (.w4 456487680709432346 387946509833243151 187958164869417146 165029259017525234) (.w4 83533761870114202 189234388777243674 407792616108299982 348537311562375862))) (.seq (.w4 372185354044643174 215693333188909762 79168095063313986 186550463693922046) (.seq (.w4 171493927560621746 81844873246217474 410889365831758734 123358957690885322) (.w4 198657023247454706 181064416009720270 461554336674984622 406671622295589486)))) (.seq (.seq (.w4 169096571324669262 189234994573939934 250870312389285582 75517042060498946) (.seq (.w4 241012968580001142 128565652271602442 343048914274422862 188380635128729786) (.w4 79170581791574226 461561398927766478 198522762610290994 205128035494336014))) (.seq (.w4 161502128549336342 15692357025608590 121680012115905542 186555596054664110) (.seq (.w4 189235982222300726 169109533542651598 456531158753413390 166013944589915365) (.w4 425177774 0 0 0)))))))
def a26 : List (Nat × Nat) := [(32,852700471748871489357690041306393204530045067318805206626694064234521),(313,2819450549081010779749147329429535),(842,10912562830318498266843978128400523),(1161,852700472552340533938499578982890086178202194261790583836682618142745),(2156,117071092433268718474207070588522282991624),(594,304927066285497809492920672442182906798110),(2967,190581222962310569294151413422551415791623),(349,1732268731915311567777546156151538624982620620569685894826991903014919),(673,15311729939012406976522),(2591,10466347315652068571511392968335364),(1451,4543767367086202039876658125144071),(3246,542280306682173467231545172107),(365,47136238002743700256097334128994717704419327557639),(1187,212282743904805038119498234992326148896746263753752760832911187975),(1485,4503207501151283107300767100395654),(1286,4543767367086238852276920896667694),(3243,6654038441566564084030370176848586465800165654722516872362789520521011205)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 44).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 54 then (if page < 27 then (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f949f213e327c4428482510492090411481f0f2f1de633c058e0a8f150829dc53109d8133424ac45588280fd61f243ca07810e3e1c4838886bd0d621a102ed05660a9a14f829d05380a1c12e422702d6056c04cc02f001a else (if page < 2 then 0x286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f7 else 0x28ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437)) else (if page < 4 then 0x296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c1477 else (if page < 5 then 0x29ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7 else 0x2a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f7))) else (if page < 9 then (if page < 7 then 0x2aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c1537 else (if page < 8 then 0x2b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc9578 else 0x2bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b8)) else (if page < 11 then (if page < 10 then 0x2c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f8 else 0x2cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c9638) else (if page < 12 then 0x2d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c9678 else 0x2dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b8)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0x2e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f8 else (if page < 15 then 0x2eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c9738 else 0x2f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc9778)) else (if page < 18 then (if page < 17 then 0x2fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b8 else 0x306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc2ff65fe8bfc97f8) else (if page < 19 then 0x30ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838 else 0x316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c30f661e8c3c9878))) else (if page < 23 then (if page < 21 then 0x31ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0317e62f8c5e98bc317662e8c5c98b8 else (if page < 22 then 0x327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c80990031fe63f8c7e98fc31f663e8c7c98f8 else 0x32f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939)) else (if page < 25 then (if page < 24 then 0x337666e8cdc99b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333a6670ccd999a33326660ccb9996332a6650cc999913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd1979 else 0x33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc) else (if page < 26 then 0x347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a0033fe67f8cfe99fc else 0x34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c))))) else (if page < 40 then (if page < 33 then (if page < 30 then (if page < 28 then 0x35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c else (if page < 29 then 0x35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d749ae835ce6b98d729ae435c66b88d709ae035be6b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc else 0x36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c36366c68d8c9b18362e6c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc)) else (if page < 31 then 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c else (if page < 32 then 0x37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d else 0x37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd))) else (if page < 36 then (if page < 34 then 0x387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd else (if page < 35 then 0x38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c41388070fce1f1c3d else 0x397a72f0e5d9cba397272e0e5b9cb6396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e)) else (if page < 38 then (if page < 37 then 0x39fa73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe else 0x3a7a74f0e9d9d3a3a7274e0e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe) else (if page < 39 then 0x3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947520ea39d463a8a7510ea19d423a827500e9f9d3e else 0x3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f)))) else (if page < 47 then (if page < 43 then (if page < 41 then 0x3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf else (if page < 42 then 0x3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff else 0x3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f)) else (if page < 45 then (if page < 44 then 0x3d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a88f509ea03d3e7a78f4e9e9c3d367a68f4c9e983d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8c3d167a28f449e883d0e7a18f429e833d047a04f401e7f else 0x3e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed13da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec1) else (if page < 46 then 0x3e807cfcf9f1f3d3e787cecf9d1f393e707cdcf9b1f353e687cccf991f313e607cbcf971f2d3e587cacf951f293e507c9cf931f253e487c8cf911f213e407c7cf8f1f1d3e387c6cf8d1f193e307c5cf8b1f153e287c4cf891f113e207c3cf871f0d3e187c2cf851f093e107c1cf831f053e087c0cf811f01 else 0x3f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d3eb87d6cfad1f593eb07d5cfab1f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f41))) else (if page < 50 then (if page < 48 then 0x3f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f81 else (if page < 49 then 0x40028000fff9ffe3ffa7ff0ffd9ffa3ff27fe0ffb9ff63fea7fd0ff99ff23fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe63fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fca3f927f20fe39fc63f8a7f10fe19fc2 else 0x4082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a002)) else (if page < 52 then (if page < 51 then 0x4102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba05640aa8151029a05240a28141027a04e409a8131025a04a40928121023a046408a8111021a042 else 0x4182830105fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2416282c1057a0ae415a82b1055a0aa415282a1053a0a6414a8291051a0a24142828104fa09e413a827104da09a4132826104ba096412a8251049a09241228241047a08e411a8231045a08a41128221043a086410a8211041a082) else (if page < 53 then 0x42068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a9074a0e841ce8399072a0e441c4838507020de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c2 else 0x428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908aa11442268449088a110421e8439086a10c42168429084a108420e8419082a104)))))) else (if page < 81 then (if page < 67 then (if page < 60 then (if page < 57 then (if page < 55 then 0x430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca15842ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144 else (if page < 56 then 0x438a87110e1a1c1438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c8a190431e86390c6a18c431686290c4a188430e86190c2a184 else 0x4410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1db43b487650ec21d743ac87550ea21d343a487450e821cf439c87350e621cb439287210e3a1c6)) else (if page < 58 then 0x44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba2154428884d10922114420883d107220d4418882d1052209 else (if page < 59 then 0x45148a251442287450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a else 0x45988b2d16522c945908b1d16322c545888b0d16122c145808af915ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29b45348a6514c2297452c8a5514a229345248a45148228f451c8a35146228b))) else (if page < 63 then (if page < 61 then 0x461a8c31185a30a46128c21183a306460a8c11181a30246028c0117fa2fe45fa8bf117da2fa45f28be117ba2f645ea8bd1179a2f245e28bc1177a2ee45da8bb1175a2ea45d28ba1173a2e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd else (if page < 62 then 0x46a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c46368c6918ca318462e8c59189a31246228c41187a30e else 0x47228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a92351)) else (if page < 65 then (if page < 64 then 0x47a28f411e7a3ce479a8f311e5a3ca47928f211e3a3c6478a8f111e1a3c247828f011dfa3be477a8ef11dda3ba47728ee11dba3b6476a8ed11d9a3b247628ec11d7a3ae475a8eb11d5a3aa47528ea11d3a3a6474a8e911d1a3a247428e811cfa39e473a8e711cda39a47328e611cba396472a8e511c9a392 else 0x48249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d2) else (if page < 66 then 0x48a69149228a450489e9139226a44c48969129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438486e90d921aa434486690c9218a42f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907520e241b4834906520c2417482c905520a2413 else 0x4928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481490091fd23f247d48f891ed23d247948f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948ce9199232a46448c69189230a46048be917922ea45c48b6916922ca45848ae915922aa454)))) else (if page < 74 then (if page < 70 then (if page < 68 then 0x49ae935926aa4d449a6934926824cf499c933526624cb4994932526424c6498a9311261a4c24982930125fa4be497a92f125da4ba497292e125ba4b6496a92d1259a4b2496292c1257a4ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496 else (if page < 69 then 0x4a30945d28b25154a28944d28925114a20943d287250d4a18942d28525094a10941d28325054a08940d28125014a0093fd27f24fd49f893ed27d24f949f093dd27b24f549e893cd27924f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d8 else 0x4ab295612aba5564aaa95512a9a5524aa295412a7a54e4a9a95312a5a54a4a92951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad29525294a50949d29325254a48948d29125214a40947d28f251d4a38946d28d2519)) else (if page < 72 then (if page < 71 then 0x4b3696692cca5984b2e96592caa5944b2696492c8a5904b1e96392c6a58c4b1696292c4a5884b0e96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a else 0x4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b7e96f92dea5bc4b7696e92dca5b84b6e96d92daa5b44b6696c92d8a5b04b5e96b92d6a5ac4b5696a92d4a5a84b4e96992d2a5a44b4696892d0a5a04b3e96792cea59c) else (if page < 73 then 0x4c4a9891311a6224c42987d30f261d4c38986d30d26194c30985d30b26154c28984d308260f4c1c983130526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fa25f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e14bc0977d2ef25dd else 0x4ce899cd33926714ce099ad33526694cd0999d332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949327264b4c90991d32326454c88990d32126414c7e98f931ea63c4c7698e931ca6384c6c98d531a26334c6498c5318262f4c5c98b5315a62a4c5298a1313a626))) else (if page < 77 then (if page < 75 then 0x4d709add35b26b54d689acd35926b14d609abd35726ad4d589aad35526a94d509a9d352a6a44d469a89350a6a04d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a45348268f4d1a9a31345a68a4d129a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b2675 else (if page < 76 then 0x4df69be937ca6f84dee9bd937aa6f44de69bc9378a6f04dde9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df4dbc9b7536e26db4db29b6136ba6d64daa9b51369a6d24da09b3d36726cd4d989b2d36526c94d909b1d36326c54d889b0d36126c14d809afd35f26bd4d789aed35d26b9 else 0x4e7e9cf939ea73c4e769ce939ca7384e6e9cd939aa7344e669cc9398a7304e5c9cb5396272b4e529ca1393a7264e4a9c91391a7214e409c7938ea71c4e369c6938ca7184e2e9c5938aa7144e269c49388a7104e1e9c39386a70c4e169c29384a7084e0e9c19382a7044e069c09380a7004dfe9bf937ea6fc)) else (if page < 79 then (if page < 78 then 0x4f069e053c0277e4efa9df13bda77a4ef29de13bba7764eea9dd13b9a7724ee29dc13b7a76e4ed89dad3b527694ed09d9d3b327654ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d293a4a7484e8e9d193a2a7444e869d093a0a740 else 0x4f909f1d3e327c54f889f0d3e127c14f809efd3df27bd4f789eed3dd27b84f6e9ed93daa7b44f629ec13d7a7ae4f589ead3d527a94f509e9d3d327a44f469e893d0a7a04f3e9e793cea79c4f369e693cca7984f2e9e593caa7944f269e493c8a7904f1e9e393c6a78c4f169e293c4a7884f0e9e193c2a784) else (if page < 80 then 0x5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f527e94fd09f9d3f327e54fc89f8d3f127e14fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cd4f989f2d3e527c9 else 0x5096a129424a848508ea119422a8445086a109420a840507ea0f941ea83c5076a0e941ca838506ea0d941aa8345064a0c5418282f505ca0b5416282b5054a0a54142827504ca09541228235044a085410281f503ca07540e281b5034a06540c2816502aa051409a8125022a041407a80e501aa031405a80a))))) else (if page < 94 then (if page < 87 then (if page < 84 then (if page < 82 then 0x5116a229444a888510ea219442a8845106a209440a88050fea1f943ea87c50f6a1e943ca87850eea1d943aa87450e6a1c9438a87050dea1b9436a86c50d6a1a9434a86850cea199432a86450c6a189430a86050bea17942ea85c50b6a16942ca85850aea15942aa85450a6a149428a850509ea139426a84c else (if page < 83 then 0x5196a329464a8c8518ea319462a8c45186a309460a8c0517ea2f945ea8bc5176a2e945ca8b8516ea2d945aa8b45166a2c9458a8b0515ea2b9456a8ac5156a2a9454a8a8514ea299452a8a45146a289450a8a0513ea27944ea89c5136a26944ca898512ea25944aa8945126a249448a890511ea239446a88c else 0x5216a429484a908520ea419482a9045206a409480a90051fea3f947ea8fc51f6a3e947ca8f851eea3d947aa8f451e6a3c9478a8f051dea3b9476a8ec51d6a3a9474a8e851cea399472a8e451c6a389470a8e051bea37946ea8dc51b6a36946ca8d851aea35946aa8d451a6a349468a8d0519ea339466a8cc)) else (if page < 85 then 0x5296a5294a4a948528ea5194a2a9445286a5094a0a940527ea4f949ea93c5276a4e949ca938526ea4d949aa9345266a4c9498a930525ea4b9496a92c5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91c5236a46948ca918522ea45948aa9145226a449488a910521ea439486a90c else (if page < 86 then 0x5318a62d4c529895310a61d4c329855308a60d4c1298152fea5f94bea97c52f6a5e94bca97852eea5d94baa97452e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aea5594aaa95452a6a5494a8a950529ea5394a6a94c else 0x5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b55368a6cd4d929b15360a6bd4d729ad5358a6ad4d529a95350a69d4d329a55348a68d4d129a15340a67d4cf299d5338a66d4cd29995330a65d4cb29955328a64d4c929915320a63d4c7298d))) else (if page < 90 then (if page < 88 then 0x541aa831505aa0a5412a821503aa06540aa811501aa025402a8014ffa9fe53faa7f14fda9fa53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ee53daa7b14f5a9ea53d2a7a14f3a9e653caa7914f1a9e253c2a7814efa9de53baa7714eda9da53b2a7614eba9d653aaa74d4e929d153a0a73d4e729cd else (if page < 89 then 0x549ea9355262a4b5494a925523aa46548aa911521aa425482a90151faa3e547aa8f151daa3a5472a8e151baa36546aa8d1519aa325462a8c1517aa2e545aa8b1515aa2a5452a8a1513aa26544aa891511aa225442a88150faa1e543aa87150daa1a5432a86150baa16542aa851509aa125422a841507aa0e else 0x5520aa3d5472a8d5518aa2d5452a895510aa1d5432a855508aa0d5412a815500a9fd53f2a7d54f8a9ed53d2a7954f0a9dd53b2a7554e8a9cd5392a7154e0a9bd5372a6d54d8a9ad5352a6954d0a99d5332a6454c6a989530aa6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50)) else (if page < 92 then (if page < 91 then 0x55aaab51569aad2559eab31565aaca5592ab21563aac6558aab11561aac25582ab0155faabe557aaaf155daaba5572aae155baab6556aaad1559aab25562aac1557aaae555aaab1555aaaa5552aa9d5532aa55548aa8d5512aa15540aa7d54f2a9d5538aa6d54d2a995530aa5d54b2a955528aa4d5492a91 else 0x5642ac8158fab1e563aac7158dab1a5632ac6158bab16562aac51589ab125622ac41587ab0e561aac31585ab0a5612ac21583ab06560aac11581ab015600abfd57f2afd55f8abed57d2af855eeabd957aaaf455e6abc95782aef55dcabb55762aeb55d4aba55742ae755ccab915712ade55baab6d56c2ad7) else (if page < 93 then 0x56ccad955b22b6356c4ad855b02b5f56bcad755ae2b5b56b4ad615abab5656aaad515a9ab5256a2ad415a7ab4e5696ad295a4ab48568ead155a22b435684ad055a02b3f567cacf559e2b3b5674ace559c2b37566cacd559a2b335664acc55982b2f565cacb55962b2b5654aca55942b27564aac91591ab22 else 0x5770aedd5da2bb35764aec15d7abad5758aea95d4aba65748ae8d5d12ba1573eae795ceab9c5736ae695ccab98572cae555c92b915720ae3d5c72b8d5716ae295c4ab875708ae0d5c12b8056feadf95beab7c56f6ade95bcab7856eeadd95baab7456e6adc55b82b6f56dcadb55b62b6b56d4ada55b42b67)))) else (if page < 101 then (if page < 97 then (if page < 95 then 0x5804b0056002bff57fcaff55fe2bfb57f4afe55fc2bf757ecafd55fa2bf357e4afc55f82bef57dcafb55f62beb57d4afa55f42be757ccaf955f22be357c4af855f02bde57baaf715edabda57aeaf595eaabd457a6af495e8abd0579eaf395e6abcc5794af255e42bc6578aaf0d5e0abbf577caef55de2bb9 else (if page < 96 then 0x5888b10d6212c415880b0fd61f2c3d5878b0ed61d2c38586eb0d961aac345866b0c9618ac30585eb0b9616ac2c5856b0a9614ac28584eb099612ac245846b089610ac20583eb07960eac1c5836b06960cac18582eb05960aac145826b0496082c0f581cb0356062c0b5814b0256042c07580cb0156022c03 else 0x5912b219642ac845906b209640ac8058feb1f963eac7c58f6b1e963c2c7658eab1d1639ac7158e0b1bd6372c6d58d8b1ad6352c6958d0b19d6332c6558c8b18d6312c6158c0b17d62f2c5d58b8b16d62d2c5958b0b15d62b2c5558a8b14d6292c5158a0b13d6272c4d5898b12d6252c495890b11d6232c45)) else (if page < 99 then (if page < 98 then 0x59aab351669acd259a2b341667acce599ab331665acca5992b3216632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb9596eb2d565a2cb35962b2bd6572cad5958b2ad6552ca95950b29d6532ca55948b28d6512ca15940b27d64eac9c5936b26964cac98592eb25564a2c935922b241646ac8c else 0x5a38b46d68d2d195a30b45968aad145a26b4356862d0b5a14b4256842d075a0cb411681ad025a02b40167facfe59fab3f167dacfa59f2b3e167bacf659eab3d1679acf259e2b3c1677acee59dab3b1675acea59d2b3a1673ace659cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd6) else (if page < 100 then 0x5ac2b5816afad5e5abab5716adad5a5ab2b5616abad565aaab5516a9ad525aa2b5416a7ad4e5a98b52d6a52d495a90b51d6a32d455a88b50d6a12d415a80b4fd69f2d3d5a76b4e969cad385a6eb4d969aad345a64b4c1697ad2e5a58b4ad6952d295a50b49d6932d255a48b48d6912d215a40b47d68f2d1d else 0x5b50b6996d2ada45b46b6896d0ada05b3eb6796ce2d9b5b32b6616cbad965b2ab6516c9ad925b22b6416c7ad8e5b1ab6316c5ad8a5b12b6216c3ad855b08b6096c0ad805afeb5f96bead7c5af6b5e96bcad785aeeb5d96baad745ae6b5c96b8ad705adeb5b96b6ad6c5ad6b5a96b4ad665acab5916b1ad62))) else (if page < 104 then (if page < 102 then 0x5e24e5dd960362a6cecde9dc72adec5bd0b79d6f2ade45bc6b7896f0ade05bbeb7796eeaddc5bb6b7696ecadd85baeb7596eaadd45ba6b7496e8adcf5b9cb7356e62dcb5b94b7256e42dc75b8ab7096e0adc05b7eb6f56de2dbb5b74b6e56dc2db75b6cb6d56da2db35b62b6bd6d72dad5b58b6ad6d52da9 else (if page < 103 then 0x77a4e7d1a1b38b2696cea91bf0b5c27450e381df335d86128bc65a0f3a2069cae449ad1afba72f2d5397ebb39f739ad499c8c369162ceceb1a69b87d63bad1e5e1bb37577f8f0e1b6531a5786cbb6da43b54163e6daad8fab3477416f0bde18b9e76e36effdb7836865e38e00de203c1c740aba25c373c42 else 0x707ae8c9dce37697752dd91d152f227210c6e9b6bb73e6b5cbd259102f1f6d5eecd1950b5006d2ecfbd9b1336a6b12bcc977ab298648cbe8dab7360a7520c515df4bb16763ee769ca5b85b64fce8edd76300d6dbedb79a7aaf4e6b14ecb18c9ae6a75e4d209afc34966744ecc1c69bbd373debf51bf82ed5)) else (if page < 106 then (if page < 105 then 0x6026bb35b9fb2797128dfd17baba3376e0c5b5b0c36086f4cc2b1d60b1596a22e3e1d65af3c5da4ce01c60b8346ff8c439c2cb4026aa4de09dd638236df4c3599aeb756683ae02d767b5b67462dfb5c8739316ef0dd19a77b6887096dc15c48afee6506ddf5ac5b77b60a0e0fdc1f38267152e6e5d6db911 else 0x655cdefdaaa384e71b4de297d3b21a6eaad05da1539266740c2c5c96b1025dd4cf4590c3ad463aceb99d62b85d5fc6dd61cb7390d5cdce4b1d17b13d64c4c74d9c3aebf75f8da7573fbb196512bb21de1369b6366df398d2386975bcda719442fd9703ad245aabb25269e0c849ba5b22261aee9a175434dc) else (if page < 107 then 0x76f8e64d7c42f736c2aebd5be239366ca2bad98152f2b7274db119e9b37f74f4bee199d337a65d2c1d57f7b3915fbcbf8574fb30c5fb8de219c12f9a6604ce19a913447754cc401ab5327263f6cbe190b32b35f38dd85c8ab6f65f9abf31cefb1fc63eecd65919322c6830c3ed879362161f2db1991833a3 else 0x1d7eb358683ecbd57dfbb0067fae1c5879afaf73d2c291b5f32db6338be2d7392f136596e4f990a2f7777e2c20dc5c3997613ed0fdd5c39be72c0c54987e35245ee2e6ad93fb64c735ae69d8032fd174c8d859d7b3b2d699eed15be32ee05da0edf57dcb4ca6728c2ad7303827)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11858 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-11858)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 58, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6906) : wantedMask i=outRhs i := by
  by_cases he0_54 : i<3456
  · by_cases he0_27 : i<1728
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
      · by_cases he13_20 : i<1280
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
        · by_cases he20_23 : i<1472
          · by_cases he20_21 : i<1344
            · have h := outPg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
            · by_cases he21_22 : i<1408
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
          · by_cases he23_25 : i<1600
            · by_cases he23_24 : i<1536
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
            · by_cases he25_26 : i<1664
              · have h := outPg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
    · by_cases he27_40 : i<2560
      · by_cases he27_33 : i<2112
        · by_cases he27_30 : i<1920
          · by_cases he27_28 : i<1792
            · have h := outPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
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
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases he33_36 : i<2304
          · by_cases he33_34 : i<2176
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
      · by_cases he40_47 : i<3008
        · by_cases he40_43 : i<2752
          · by_cases he40_41 : i<2624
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
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
        · by_cases he47_50 : i<3200
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
          · by_cases he50_52 : i<3328
            · by_cases he50_51 : i<3264
              · have h := outPg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := outPg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
            · by_cases he52_53 : i<3392
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
  · by_cases he54_81 : i<5184
    · by_cases he54_67 : i<4288
      · by_cases he54_60 : i<3840
        · by_cases he54_57 : i<3648
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
          · by_cases he57_58 : i<3712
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
        · by_cases he60_63 : i<4032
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
              · have h := outPg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_74 : i<4736
        · by_cases he67_70 : i<4480
          · by_cases he67_68 : i<4352
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
            · by_cases he68_69 : i<4416
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
          · by_cases he70_72 : i<4608
            · by_cases he70_71 : i<4544
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
            · by_cases he72_73 : i<4672
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
        · by_cases he74_77 : i<4928
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
          · by_cases he77_79 : i<5056
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
            · by_cases he79_80 : i<5120
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
    · by_cases he81_94 : i<6016
      · by_cases he81_87 : i<5568
        · by_cases he81_84 : i<5376
          · by_cases he81_82 : i<5248
            · have h := outPg81 ⟨i-5184,by omega⟩
              rw [show 5184+(i-5184)=i by omega] at h
              exact h
            · by_cases he82_83 : i<5312
              · have h := outPg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := outPg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
          · by_cases he84_85 : i<5440
            · have h := outPg84 ⟨i-5376,by omega⟩
              rw [show 5376+(i-5376)=i by omega] at h
              exact h
            · by_cases he85_86 : i<5504
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
        · by_cases he87_90 : i<5760
          · by_cases he87_88 : i<5632
            · have h := outPg87 ⟨i-5568,by omega⟩
              rw [show 5568+(i-5568)=i by omega] at h
              exact h
            · by_cases he88_89 : i<5696
              · have h := outPg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
          · by_cases he90_92 : i<5888
            · by_cases he90_91 : i<5824
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · have h := outPg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
            · by_cases he92_93 : i<5952
              · have h := outPg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := outPg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
      · by_cases he94_101 : i<6464
        · by_cases he94_97 : i<6208
          · by_cases he94_95 : i<6080
            · have h := outPg94 ⟨i-6016,by omega⟩
              rw [show 6016+(i-6016)=i by omega] at h
              exact h
            · by_cases he95_96 : i<6144
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := outPg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := outPg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := outPg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
        · by_cases he101_104 : i<6656
          · by_cases he101_102 : i<6528
            · have h := outPg101 ⟨i-6464,by omega⟩
              rw [show 6464+(i-6464)=i by omega] at h
              exact h
            · by_cases he102_103 : i<6592
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
          · by_cases he104_106 : i<6784
            · by_cases he104_105 : i<6720
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
              · have h := outPg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
            · by_cases he106_107 : i<6848
              · have h := outPg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := outPg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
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
