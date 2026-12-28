import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 42).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4281080410103040410003b80e803980da035c0d403380cb03180c002e80b702d80af02b40a702840a00268092024008b0228089022008501b40620184060017805d017005a015804b0128048011c0460114044010c03e00f003b00b002b009c0260094024006c01a00640180058014 else 0x7b01eb07a81e507901e307881d7072c1c807181c207041c006fc1be06f41bc06ec1af069419706541940648191063018b05f417c05ec17305c816c05a8164057815d055c14f053414c052c1450510143050414004fc13e04ec13a04e413804d813504cc12e04b41260490123048811f) else (if page < 3 then 0xac02af0ab82ad0aac2aa0a9c2a60a902a30a8029f0a742980a542930a202850a0427109c026f09b826b09a826909a02670994264098c26209742590960250093823808c821b085c216083420b08202070818205080820108001ff07f81fd07f01fb07e81f907e01f707d01f207c41ef else 0xe643950e503880e183750dc036e0db436c0dac36a0da43680d8435e0d3833d0c943240c503130c103030c083010c002fe0bf42fa0be42e10b802dd0b702db0b682d70b582d50b502d30b482d10b402cf0b382cd0b302cb0b282c90b202c70b182c50b002be0ae82b60ad02b30ac82b1)) else (if page < 6 then (if page < 5 then 0x125048e122048311f047b11e847911e047411c8461116845911604551150452114444d113044b111044210ec43a10e443810dc41c106c416103440c102c40a10244080fe83f80fd83f30fc83f10fc03ea0fa03e60f7c3d60f403cf0f2c3ca0f243c30f083c00ef43b90ee03b70ed839a else 0x16ec5b316c85ae16a05961654590163058b160857d15e0573150454014fc53e14f453c14ec53a14e453814dc523148451f147451c146c51914605171454513144850f143050b1428509141c505141050314004fe13ec4ee13ac4e813904e313884d4132c4ca13244b612cc4b212c04ae) else (if page < 7 then 0x1afc6be1af46b21ac46951a486891a0c67419cc66f19b866d19b066b19a06671994664198c662198465f197865d197065b1964658195c653194864f193864d192c64a191c645191063e18f463c18d463018ac62a189c6241888620182060017f05fa17e05f317c85ea17a45d117205c2 else (if page < 8 then 0x1f307cb1f247c51ef87bd1ef07bb1ee87b91e7c7991e587951e507931e3c78e1e287891e1c7821dcc7701dbc7651d7c7561d547541d4074c1d107431d0873d1ce07341cc472f1cb872d1ca87291ca07271c8071f1c7871d1c7071b1c4c7121c3c70e1c3070b1c247071c0c6fe1bd46cc else 0x259895e2550950253492f24b892c24a891a245c90d241c8fa23e48f023a88e923908e123708d723508d323388cb22ac82b209c8262090820207c81d20688152050812203c80720047ff1ff47fc1fe47f81fdc7f61fd47f41fcc7f21fc47ed1fb07eb1fa87e61f6c7d81f547d21f3c7ce)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x29bca6d29b0a6b29a4a68299ca64298ca622984a602970a5b2968a592944a4e2930a4a2918a45290ca422904a4028fca3d28f0a3b28e8a3928e0a3528c4a3028aca29283ca0a281ca0428009e127789d527509b926d89b026a89a5267099b2660996265098e262097b25c496e25b096a else 0x33a8ce6336ccda3358cd53344cad32b0ca53290b312cc0b2f2cb0b2b2ca8b292ca0b252c90b232c54b142c40b0f2c2cb0a2c14b042bfcafe2be0af72bccaf22b38acd2b14ac42af4abc2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a8029fca7e29f4a7629d4a7429cca7229c4a70) else (if page < 12 then 0x3b70edb3b5ced63770ddb3768dd73758dd53750dd33740dcf3738dc136f4dbc36dcdb336c8dad36b0da8369cda33688d7435ccd7235bcd6e35b4d6c35acd68359cd663564d583550d53353cd4e3524d483510d4334fcd3e34e8d393454d143414d043400cff33f8cfd33e4cf833dcceb else 0x3eccfb23eb8fad3eacfa73e98fa53e60f973e48f7f3df8f7d3de8f793de0f773dd8f733dc8f713d8cf623d74f5c3d5cf533d48f443d0cf423cfcf3e3cf4f3c3cecf383cdcf363ca8f293c94f243c80f1f3c6cf1a3c58f153c20f073c18f033c08f013c00efc3becefa3bb8eed3ba4ee5)) else (if page < 15 then (if page < 14 then 0x42f50ba42e10b342b50a942950a1421d086421507e41f507c41e507841dd07441cd07141a906941a10654191063418105f417905d416905940a102740990234089020407d01c406d01a4015004400d0003ffcffe3ff4ff93fe0ff73facfea3f78fda3f64fd73f4cfd23f44fc53f10fc0 else 0x47911e1477d1d8474d1d1471d1c546e51b746a91a9469d1a0466d199463918d4631185460117e45f117545b916c45ad161457915c4561150453d14d452513344c913144b512644911234465117445910c442910843fd0fe43f50f443c90f043a10e643910d1433d0cd43210c5430d0c1) else (if page < 16 then 0x4cdd3304cb13294c9d3224c7d31e4c593144c253084c192ff4be92f84ba52e74b652d84b592cb4b212c64ae52b64ad12b34a9d2a44a8d29a4a6128d4a1d28549dd27549a9264498d2624961252494124e490d242490523a48e5238488d221487d213484520f480920047f91f247c11ee else (if page < 17 then 0x51c146c51a5468519d466516d45a51654585159455510143f50f943750d943550a5428509d4265075418505d416505540f503540c5029409500d4004ffd3fe4fe53f84fdd3f64fd53f44fcd3f24fc53ef4fb53ec4fad3ea4e3537d4dc93714da93644d893564d513494d1d33f4ced339 else 0x5561547551154354fd53c54e55255491520547d51c546d519545551454354f953d54f253a54df53794d553494ca53214c052b54ac52ad4aa52994a552914a1527d49e527549c526d499526149652554935249491524148f5239488521d4865215484520d47e51f547b51e947451cd472))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5ad96b25ac16af5ab96aa5a996a05a5d6955a5168f5a3568459e567159bd66c59a96695981659594164e592d648590d625587161b586561658415f357c95e857915e057195b956dd5b556bd5ad56955a456895a1567d59756595955651592560957755d956d55b15695595560557d55d else 0x5fb17e55f8d7db5f617d55f4d7cf5f357cc5f017bf5ed57b45ebd7a45e857a05e217815e0177d5df176f5da97595d4174a5d197435cf57385cdd7365cc572e5cb172b5ca57285c957245c717115c2d7055c116f25bbd6ee5bb56e95b916e15b756dc5b5d6d65b496c95b056c05af96ba) else (if page < 21 then 0x6549951650593564b592b648d91c645190d63ed8ed63718d363158c262d98b562d18b262bd8aa62998a4628d89c626d898625d896624188f623188561ed86d61a9853611183e60e983860ad82a60a181c606d8196051812602d80a601980560118025ffd7fb5fe97f95fcd7f05fb97ed else 0x6b01abd6ad9ab56ac1aaa6a9daa66a79a986a51a8669f5a6d69a9a64696da57694da506939a4b6929a496919a3d68d1a226881a1e6861a1568219e567859c966fd9b666cd9b266c59b0669199f667999d666199766559926631986660998165f597a65dd97565d1973658995f6579956)) else (if page < 24 then (if page < 23 then 0x6f7dbda6f65bd86f5dbd46f41bce6f21bc46ee1bb66ec9bb16ec1ba76e99ba46e89ba16e7db9d6e51b916e41b8d6e15b846df1b7b6d7db5d6d6db596d5db556d2db496d21b426cf9b386cd9b356cb5b2b6ca1b236c85b206c79b1a6c65b176c55b146c45b106c21aff6bd5af46b29ac5 else 0x7329cc8731dcbc72edcb772cdcb072b9ca97295c9b7261c977255c90723dc8e7229c8071f5c7371a1c647189c557141c4e7129c4070edc3970d5c3470cdc2e70adc2a70a5c227085c207075c1b705dc167055c12703dc0d702dc006ff5bfc6fe9bf66fd1bf36fadbea6f9dbe66f95be3) else (if page < 25 then 0x7a29e897a19e8179f1e7879d9e717981e597951e517931e4078f5e3a78dde2f78b9e21786de1677d1df277c5df077adde87799ddf7769dc37701dbe76e5da97685d8375edd7975cdd67758dd617581d577515d3574bdd2e74b5d2c74a5d237481d1c7461d1573a9ce8739dcde7365cd3 else (if page < 26 then 0x801a0007fd5ff27fc5fef7fb1fe77f81fd37f3dfc77f19fb37ea1fa77e81f9f7e71f977e39f8c7e2df837df1f7a7de5f787da1f667d95f647d89f607d6df587d59f507d39f4d7d25f3e7cd1f1d7c71f1b7c69f197c4df087bf5ef97be1ee27b79edc7b69ed37aedeaa7aa5e997a41e8b else 0x84c2121848211f845210e840a0fe83ca0ef83b60e3837a0d1833e0ce831a0bb82ca0b082ba0ac828e091823608c81f607381ca06d819e064817e057815a055814204f813a04c812e04280e603780da03480ce03280c603080a6027809a024808a021807a01b806a019805a014802e008)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x8b5a2d58b522d38b422cc8b2a2c98b222c68b062c08afe2bc8ad22b38aca2ac8aaa2a88a8e29e8a5628f8a3a24c890623a88e2236885220f88021fa875e1d3874a1d1871e1c586ee1b186ba19686561918642188861a183860a17f85f217585c21628572159855a14484fe13b84ea136 else 0x921e47d91f247b91ea47991de473919e45a9162453913e44e9136425905a40e903640b902a4068fea3f88fde3f48fce3f28fbe3d48ef23a98e8639c8e3638c8cf233a8ce63388cd63328cb632c8caa3268c9231f8c7a3198c5230c8c2a3098bf62ed8ba62e88b8e2e28b862df8b7a2dd) else (if page < 30 then 0x98ae61f983660197b25e197825de97725db972a5c896fe5be96e659d9652593964a59196365889616584960a56f95ba56c95ae562951654094ea51d9472518945e515945251193b24eb93924e3934e4d293464cf933a4c3930a4c192ca4b192c24af929e4a4928649d923a48c922e48a else 0xa28e89ca1c2869a15e84aa0e2836a072812a04280aa00a7f59f467c39eea7b99ec67a69e6a7699da27669d967629d7a7599d5e7499cfa73c9cc67259c9271f9c5a7109c3e70e9c2a7089c127009bfa6ee9b9a6dc9abe6ad9a7e69b9a5669499fa67b99ea679999264a98fa63a98e662f)) else (if page < 33 then (if page < 32 then 0xa9b6a67a98aa5aa942a48a906a3fa8f2a30a8a2a1ba846a0ea836a06a8069fea7f29fba7ca9eea78a9e1a75e9d6a74e9d1a7069aea6aa9a6a68a99fa66a997a63e98ea63698ca62e986a606968a54a94da52a947a4ca92da46e905a4028ffa3fa8e7a3528c8a3168bea2f28bba2e68b1 else 0xb0c6c2eb09ac25b07ec1bb066c17b04ec12b03ec0baff2bf4afbabe4aefebabae92b8dadaeb67ad96b64ad5ab47ad0ab3aacd2b32acbab2bacaab29aca2b20ac76b18ac56b12ac46b0fac3ab0cac2eb07ac0eaf6abc6af0abaaae8ab8aae0ab7eadcab6ead9ab5aa95aa3ea88aa0ea6e) else (if page < 34 then 0xb60ed82b606d80b5fed7eb5f6d61b50ed40b4f2d3bb4dad32b4c2d2bb44ed0bb422d07b406d00b3decf6b3d6cf3b3cacedb3a6ce7b37ecdab34acc8b2f2cb9b2cecadb2aeca8b29eca5b276c9ab262c8eb1fac75b18ec62b182c5ab166c54b14ec4bb12ac44b10ac3eb0eec37b0dac32 else (if page < 35 then 0xb722dc7b71adc5b712dc3b70adc1b702dbfb6fadbdb6f2dbbb6eadb9b6e2db7b6dadb5b6d2db3b6cadb1b6c2dafb6badadb6aedaab6a6da8b69ada5b692da3b68ada1b67ed9eb676d9cb66ed99b662d97b65ad95b652d93b64ad91b642d8fb63ad8db632d8bb62ad88b61ed86b616d84 else 0x2e4db7c6de8b79ede6b796de4b78ede2b786de0b77eddeb776ddcb76eddab766dd8b75edd6b756dd4b74edd2b746dd0b73edceb736dccb72edc9))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2273 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 33, refAt (2240+i.val)<11854 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2273) : refAt i<11854 := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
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
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := inPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := inPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := inPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := inPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := inPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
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
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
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
          · by_cases he25_26 : i<1664
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := inPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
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
          · by_cases he34_35 : i<2240
            · have h := inPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := inPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6800, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2273) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 6800, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 317440846016619393 319694935133331942 95210085703132035 40188341906381338) (.w4 18225519862024834 293934825219883550 170089795493758242 85639210573826742)) (.seq (.w4 319828895340762694 50737769427701958 250728545080247710 45529949755347238) (.w4 27097161474310150 218075510903087766 91134152992162730 353276177882606))) (.seq (.seq (.w4 319265825160633106 251296515874949718 51159642609754598 94620538231529410) (.w4 29346573158913922 91834164029229346 252277138596503530 88744742724113814)) (.seq (.w4 157841892963324102 77337683034837386 250733505671792058 217228315627032870) (.w4 46938750788766238 243827709347561982 180498670022370110 82692592574341990)))) (.seq (.seq (.seq (.w4 92825103139014066 319729896378663682 18225635778041733 93804299869686402) (.w4 87054561405635254 252278564362982634 53412731100273194 170224820699471830)) (.seq (.w4 93107591766803202 33012671435838622 17945024093159802 211108389258550) (.w4 217938630233751562 154323369935312950 157700966496805694 251289583714242934))) (.seq (.seq (.w4 53841407478532638 72974911079778290 90714040813684146 121782800467042966) (.w4 90850848500031230 283656418522604391 91700204138993718 319306403800882150)) (.seq (.w4 23573531679333321 10632996955685782 106046485715817842 118855448386014610) (.seq (.w4 275640119926661098 122093484220162582 157278758320151306 91135192459577878) (.w4 51301247657254382 50596675449849262 198623394427379650 225395994874675594)))))) (.seq (.seq (.seq (.seq (.w4 42010928427106722 122374877551854974 2182026004730054 225430985933258854) (.w4 106468960099439281 229334497014778830 188385900721015194 50596675609370266)) (.seq (.w4 311532100890724570 2188060351597018 218077452166692966 44123983824751150) (.w4 243827709328556958 88318325474134186 56648434784084798 269591388513306034))) (.seq (.seq (.w4 176000438154535398 228213162508356782 55243198764354978 157419491455606762) (.w4 58621972256854218 50596675449850230 51722609743694054 243827709329738202)) (.seq (.w4 56656208768207182 269591388513306034 119002387693476519 154467045038821574) (.w4 91135192459581494 289711376688979438 240035996389018946 56649611750349062)))) (.seq (.seq (.seq (.w4 151084389010835674 286050506350593486 311532100889027442 91697128859179990) (.w4 305338208081615846 287464688808794375 225394843664188370 250723846245777562)) (.seq (.w4 249461912063514678 269585440169986606 52288587653649458 319271721902736818) (.w4 305339488192111422 198231507785652487 214140208282143686 188379505597030378))) (.seq (.seq (.w4 243549941006402710 269585431492497610 50596675633482286 181903798636710106) (.w4 51300410226575822 317443148385158574 92819081831588654 231628228580803330)) (.seq (.w4 287460080488877005 194438566230299686 351845912085534 231590978322634782) (.seq (.w4 90850659463403782 269585440169986606 286050506350594266 311532100889027442) (.w4 239749546807370214 174730958428114322 51159642607001070 151085406975500226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 290702234199232886 91135192459577878 121815728909786606 290737784642277750) (.w4 91271982943510625 290697012602669446 214140538880984334 231587263011297630)) (.seq (.w4 2885941199707322 121670696413501794 157700966576360838 91693246211887478) (.w4 79736014248025062 19500871705888178 311532100889027442 174697476073398758))) (.seq (.seq (.w4 274230150807488702 102955406261298018 37084437915306866 250723837696213146) (.w4 243834353829740554 319269870939869478 251289583714242758 79737105335912990)) (.seq (.w4 316879184600696242 225435779178889770 307022312192544049 90850848500028902) (.w4 180498669989338606 51159642609753062 68614929931542466 177684667743799194)))) (.seq (.seq (.seq (.w4 28930334977236122 283236675895364110 284362764650351922 151367783755096338) (.w4 64671648447795590 83530231303833586 88315542096512418 180498670109524522)) (.seq (.w4 51159642609753062 122090134158254018 99257204384403654 31739892091786122) (.w4 77478772903450090 151084406072740034 58619532659331446 90714040813684146))) (.seq (.seq (.w4 298054484879673682 305332753662681353 204002469645484370 24002963861605394) (.w4 90854147141206666 51300788294060574 81135989084456366 118856045407964562)) (.seq (.w4 16509565589983606 265226404771725314 121958128351912202 200623903223648498) (.seq (.w4 122090597993221522 91130322027747766 181903798847348206 93099444268108238) (.w4 305337649860908042 286050506350594350 231628228666523986 218081394713493657)))))) (.seq (.seq (.seq (.seq (.w4 91135192459582226 258608864222485998 151087713311722666 91130321965879670) (.w4 180498670021058030 51159642609753062 47361894214508482 275075142841731458)) (.seq (.w4 213998568945156098 122097062045883298 2885941199708438 11900974488292202) (.w4 90850848500025898 316878682126748206 93107355752792618 305337649860908042))) (.seq (.seq (.w4 286050506350594350 284079975337859511 122233744904363938 121675171764314090) (.w4 157841892963324102 51159642606995990 286050514940790934 44440673022446030)) (.seq (.w4 195417256103320221 270147986430171510 157841905815590122 79729331241295342) (.seq (.w4 93099418405636246 88737509935354890 243827709343376238 181910082305066222) (.w4 51300410226575822 316880142597162414 211713462809862806 287459521012663102))))) (.seq (.seq (.seq (.w4 151090844399766702 91697128948828694 154467620564704230 204745302216081918) (.w4 204711303475432637 200623800144562438 298012458549447218 70916387050902)) (.seq (.w4 217238052115127254 154323369935312950 157982643272353006 269585440021350934) (.w4 181912710627533614 52288587867032014 225396595983321658 51301338083171302))) (.seq (.seq (.w4 298053883599586734 74525742347783109 118860563759041038 121958124223007914) (.w4 228628872433175954 188382653890628010 157700966462851946 91693246211887478)) (.seq (.w4 79729971395234334 51441126171412506 317434000133523986 180498670109532822) (.seq (.w4 82692592574339334 231592266657367474 238904980189454614 91833721645893894) (.w4 270146435855092606 247043478 0 0))))))))
def a0 : List (Nat × Nat) := [(2255,6494028621051861508112),(2265,594271970958491884219779260433),(2268,594271972471156422361104097297),(1772,2241442699256096322673372571045676921735454737),(1911,304926401387474376317598142825325851418641),(2065,326699653445297300471825957422807793246225),(1601,8855229883483740520493),(486,23021338301374413106818401554219193770533517107217),(2114,1918038332416652161389013674448672724086939665),(2015,60753614173892058791911441),(1645,6494028621051861934125),(315,2687513410033689123750691858180570014426701841),(1697,747754171181781966839313965067),(1454,18362054697521998259599287094880528981455544885265),(2117,6494028621053137338413),(1953,6494028621051861778477),(1884,158857977715171762866800462576831001197330698443682653617592040003517208951922310052088972885530853622284618779680772)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 227646029430328185 70916387045478 217238052115127254 274935397455829046) (.w4 180498670152261910 317434000048327226 157982647631548614 91135192459577878)) (.seq (.w4 82685707792096750 51582649614402994 316879962208535990 275781329950516031) (.w4 225427811736421554 10908347354387437 110132120584651818 91135192459581702))) (.seq (.seq (.w4 51159642582883822 37085674690650050 94371926973416614 111816976074869210) (.w4 276200729100356706 110380443969458374 74804734602319010 110135487844917090)) (.seq (.w4 51300457415119442 250728545203062190 112239686797037862 276200729058026098) (.w4 111541088803690550 91698700758225270 92825691642600422 151931587524270518)))) (.seq (.seq (.seq (.w4 255229370074335470 20056417188251898 37514742152632882 92825468261045454) (.w4 310259218393930166 90850668074829210 61856597935196402 80151543706355438)) (.seq (.w4 111677965164545474 353048662318762 217228315454675730 269585440082431074) (.w4 200483243193207342 53841407368170106 286050506350593486 281827277948885431))) (.seq (.seq (.w4 57635418155196122 110135848623344166 197249016912218518 250725452626856270) (.w4 48625349978953782 211512334024714 151086493479278642 88180263549340206)) (.seq (.w4 251292293840704670 51159642609754598 13024627128901570 287323371500798478) (.seq (.w4 42433811139463678 62418963826279230 51863665029088674 92961820633925054) (.w4 111542888498922534 18551482163073398 35819952092286025 91269972779403234)))))) (.seq (.seq (.seq (.seq (.w4 29348643506028810 180780497242751286 254109809497281106 274088927997528646) (.w4 90850865625760806 87752008028325306 154186347470588434 9928622211143734)) (.seq (.w4 353327648801890 212478508210962 91695273393330226 185705806932937246) (.w4 82690943240964694 286759700183714930 52285619836884546 151090423318119858))) (.seq (.seq (.w4 25969452126806502 91269972918737986 90847734581495962 286050506350594206) (.w4 111541088803690550 286755430780047734 269585221033331826 180040144881130470)) (.seq (.w4 282679519685708298 227790220085103698 104644041351301618 112244269581403706) (.w4 93107385626329614 92118194597075474 153621086987819446 71566655738284666)))) (.seq (.seq (.seq (.w4 51301337848153550 111684704186467758 218077447781818026 269585440169986606) (.w4 243827709352019042 316875254953610338 112207651906195654 179516093244441638)) (.seq (.w4 269585440169987186 286050506350594350 353048671355934 111542888498928402) (.w4 234865001765212534 35825965123313033 38917302198143522 37374167688614554))) (.seq (.seq (.w4 90850865680026194 51301492464747938 34274283635672494 111675560021399882) (.w4 151086493479280298 38951932515918310 145175862597586981 144611834606584338)) (.seq (.w4 143485956173795030 142782285910970086 141937886749986554 141234225077358354) (.seq (.w4 140390324132450090 139545413870096182 138841760787402574 137715882354610030) (.w4 136871478898397058 136449296512913306 135604897336594354 134760493880512454))))))) (.seq (.seq (.seq (.seq (.seq (.w4 134056827912785886 133353170535256050 132508771374141458 131805101111316514) (.w4 147145530304696150 35681783170145730 111964903510446134 81141284592488690)) (.seq (.w4 234823331888041078 50596675476720090 154182211436351334 157560327779455354) (.w4 45529949758620878 250723945229647878 139402077878555698 140108759003238786))) (.seq (.seq (.w4 243827709349796170 130397279550640330 129271340987784134 127582439586467406) (.w4 126315763631722014 125330562460749306 154468127428513254 218080011873488906)) (.seq (.w4 634549352858574 111821442880576078 217228315508545970 51301338032835118) (.w4 153615331730982318 111542888498930326 151091364014793534 125934185888549406)))) (.seq (.seq (.seq (.w4 18651138332232761 101127558575626942 3595869130919418 153617663663735122) (.w4 359495205191834 154466834703915038 317441833962638438 157278754174608174)) (.seq (.w4 91135192459577878 51301338083171822 245490872314037678 229618497231717054) (.w4 229652925900324942 305894921834007853 148689167186729342 220753689159337074))) (.seq (.seq (.w4 41455739485231606 51159642599395702 242704506729209794 263254001245159502) (.w4 4441256029652190 148273603329328482 251289583767587358 88878496438490450)) (.seq (.w4 173571245495223842 222301097117942450 305611823207615734 84654516426971422) (.seq (.w4 148134936062657970 12314614208991350 71753912747102 83813785141845298) (.w4 251289583776112014 14569102697237022 305654674210233302 115062223537507657)))))) (.seq (.seq (.seq (.seq (.w4 72692903554914170 55246201083594570 90850848500025822 56649620288375342) (.w4 286050506350593486 242704506935773686 220791253040040106 233842997037304745)) (.seq (.w4 245490691885047010 304066854892536682 305619579993917246 242711305725352066) (.w4 71706833263930 48485084802260274 91132048661348358 251289583767592430))) (.seq (.seq (.w4 305332753528984914 203023212735466066 157278754053884582 52285705932709358) (.w4 242710528237438386 115053281303498883 65235388613594154 266210961661953866)) (.seq (.w4 93099349684063690 157276980201461890 51301398013217326 50596675477243310) (.w4 242711305662439362 263254001245159502 192044328007303638 251289343196074182)))) (.seq (.seq (.seq (.w4 148733659002112170 13863070124802245 14572014626734438 156148610748582354) (.w4 166850930357896406 41455739485231138 242707934319675894 263254001245159502)) (.seq (.w4 16537030698139814 33433178630849758 91132048661348358 251289583767592430) (.w4 305332753528984914 305759896674402699 34551476690945242 251289583776105626))) (.seq (.seq (.w4 242706323706939894 263254001245159502 192044328007304414 13907144991248582) (.w4 205409875673943009 193728805681170238 85503828966445290 157282267283658910)) (.seq (.w4 84655783321471534 286050506350594422 148415333180969078 90850659559611706) (.seq (.w4 269585040738027854 121528812019686723 180216611094962675 305761253758930086) (.w4 251291593820803450 172591646 0 0))))))))
def a1 : List (Nat × Nat) := [(1601,33618596720928577262306859594808917536311947419692),(1645,4868214111759832498210838493364240),(1668,40046482289182559802667558666967941137),(2213,96768567279754),(2171,500929875318890612528821483362015810945069),(1056,2821370967268015411996353698230430020588118032),(98,2676323564679475587821505772728546573768949776),(1872,189339000859321642912057819635326288815161129067454480),(2172,628935806167483826364870033454),(1316,14081187079255139568248921036050516609188839109252421996932795608116756526)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 85218338125321361 51864210490459570 51441126171411902 269584344791982018) (.w4 66503112741262483 90426561709541726 186272175621996902 157279797644951966)) (.seq (.w4 51301415170410854 148269682290394542 148415332957494002 262967999154822458) (.w4 269585040738027854 12601688695874022 65235040733039530 107179257639929674))) (.seq (.seq (.w4 50738413761664146 242704536976819614 263254001245159502 305338006133342678) (.w4 95918793891943571 195703472812266546 263532211826133590 269587458711294082)) (.seq (.w4 51300410138632678 88744493584549294 91978216209750770 215261602754401962) (.w4 197809101911432470 124626857735029094 200909900888872506 41448244837420238)))) (.seq (.seq (.seq (.w4 308289262907098942 85221348963585402 50738413662832050 311525168782575006) (.w4 250723919482915290 27936896342364282 17811317423408350 91132048661348358)) (.seq (.w4 251289583767592430 305332753528984914 220892261850189955 89864496263266674) (.w4 250730550752646474 13905233757671546 107031257413779953 90566805060521250))) (.seq (.seq (.w4 30332194057587910 221732310361375214 191755251048582610 119704988662171678) (.w4 12598764748868854 115053341433075258 266206962887101482 92822938466591290)) (.seq (.w4 157278754063323266 51159642599393814 242711305662439362 263254001245159502) (.seq (.w4 17811317423407574 148273603329327738 91694994367646238 287988624538147814) (.w4 88458148061054442 226238319303526638 30055079684018642 56651454151985670)))))) (.seq (.seq (.seq (.seq (.w4 51300740852943090 50596675449849262 286050497760396810 242704506935773686) (.w4 12322564105640918 48492089884869726 91132048661348358 83812011226894450)) (.seq (.w4 269584344802073574 90573912105525734 177262489617106954 48490840294490606) (.w4 91132048661348358 251289583767592430 95915370902785390 305334780838874278))) (.seq (.seq (.w4 72836600281596399 85964739091040778 304064282207132481 84374965406079966) (.w4 113930310404475274 120966798429980498 83815125065468150 51301337877647734)) (.seq (.w4 201053009292101038 2751156559874582 16544688756300758 33425452229525506) (.w4 148273603329328482 91694994367646238 148691967787867110 66079219759024722)))) (.seq (.seq (.seq (.w4 305334780692860282 85959958872007318 13018584914007557 220891072269588766) (.w4 242708513934477374 23048476128254934 13024958769726061 89862928681206626)) (.seq (.w4 148415333180971118 87470460174111071 75232333008143926 258469063988811258) (.w4 71144962963997326 254109809587982686 200202700002101770 250873848020800686))) (.seq (.seq (.w4 65939204924967950 157701181159442246 51441126246519158 87752128306152954) (.w4 51159642609747426 50596675463087838 201053009109262274 2751787776674326)) (.seq (.w4 12322564105640918 262967999176049110 148273603329327738 91694994367646238) (.seq (.w4 148691967787867110 85921505890208338 300545226444800655 56368231065519614) (.w4 71854762229957390 95638787794870634 252281368948573550 92817075966904998))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157278753971046794 56654507812527598 286050506350593486 90852184384276982) (.w4 71569413573082 85959958930332978 157277847811984765 51159642609753062)) (.seq (.w4 194994759033921474 251291585105823574 51159642611588590 74807645771767746) (.w4 300588317998784450 90568157969188837 252413211646296434 118720345962126302))) (.seq (.seq (.w4 12598764748868830 83950356506547770 65939222104837134 71569812516177734) (.w4 89728878395196850 263254001245159502 17811317423407574 269585440139182086)) (.seq (.w4 242704609931366514 305337649736388726 193728070147736734 158684385153589710) (.w4 66641677047892614 95920297133803330 85927003642202202 263257123591359034)))) (.seq (.seq (.seq (.w4 151086222930549490 91698700819828938 85219072559094758 51582649614402994) (.w4 201053009292101046 121918388278856214 169523542522141274 16537992914081882)) (.seq (.w4 30054134856351746 91130321965875610 286050506350594406 251289343212722954) (.w4 42153714839390378 151086493488843946 30056810460775255 157278754073545158))) (.seq (.seq (.w4 51300543514222062 118824319590663598 30050183388929230 265926171021216306) (.w4 219342612043989866 91693246211756430 84655783286737438 286050506350593506)) (.seq (.w4 65657755838777846 83818681286462634 151085419706260454 219383878156489078) (.seq (.w4 43844643370637385 7678527499469270 14430053016207474 177965583305376594) (.w4 246931626565504226 70589950399782 14428279312817098 205409991453251066)))))) (.seq (.seq (.seq (.seq (.w4 91835873480742274 219343105860503902 122092328873953298 91693246211756430) (.w4 53840316390644710 85218166333179890 50737537489503666 243548961906951582)) (.seq (.w4 114069738015493510 151086493665527614 169524980381229542 146156386356498914) (.w4 231308514480984126 88177888517887078 184859620816784654 1900194734347746))) (.seq (.seq (.w4 151230765621904314 91135192459577878 58618759533108718 50596675450504706) (.w4 243548931865905654 254105252625974446 254667214699038714 51159642599394246)) (.seq (.w4 157277770589478850 272643939045150918 87616626528689614 271984011935817726) (.seq (.w4 157420440613097682 157841901547360458 87751552964956554 54115125541013122) (.w4 50596675476719126 286050497760396810 71849195866887762 16507031486930458))))) (.seq (.seq (.seq (.w4 250731474336284674 182187365396054238 254666725087709158 106053452106112538) (.w4 92966197309672754 269585440169986606 286050506350594034 90851909506370038)) (.seq (.w4 92819854753340170 151086493488841878 280704641287823846 496169696958154) (.w4 17670193599157110 214132090891213598 26388719547523162 91135192459577878))) (.seq (.seq (.w4 50596675477249518 92819854868160450 151086493488841878 223422861105470827) (.w4 71854775224698854 88180336725658930 55241721403345090 71569812595345886)) (.seq (.w4 51159642612106882 286050523530987386 45712168258570578 14433678103747589) (.seq (.w4 91135192459576046 121809556850679278 245348713065812342 191756006962168670) (.w4 224125886980493922 208765710 0 0))))))))
def a2 : List (Nat × Nat) := [(98,12203332341915156994304774549807911169350193141082344820148500769764876294),(519,27588519774469358098526416957534399081272054194180),(1111,231988358851867646899171683065798145373553747036545030),(163,596747854542160217948006498368),(2135,77076437438329787558125706),(534,328061614370154628871456870537607917338669),(1056,425899736339854577961156321296),(1558,2676352150392585225147356441044724717097418797),(1940,386138964521687385592377175497212139451967964119662603),(1294,190088386258760267345612376807988461396057420985270336),(1889,2676326288932699233822017198566357834180067373),(324,12806758886331747816409858979702859410891526715494569532039209),(1882,1563325059366668434616688046994353222214322761210559537183),(1592,90718199087732838648241893747043945896332648694477816269940333729951285350277596294515560321411432809746583669337133405207355398)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173460296575949025 156293896408859102 216813898528266334 17663768159524026) (.w4 146296741806276610 91130321965879354 286050506350594034 121809556830886666)) (.seq (.w4 106053366390917458 157277873526868010 46098142763520198 249182481492279306) (.w4 16538083190315990 89438796489490434 264941949181304358 45672551413516742))) (.seq (.seq (.w4 92817634390904210 65235143821170778 120263115228251978 157278955895200522) (.w4 269585440169986606 51300431627355642 311525168782575022 90850659559608450)) (.seq (.w4 306599862360449510 164037224255786298 65235315517621430 89729617194192298) (.w4 250726608047117650 217228315567790134 251289583880702494 305337422018052606)))) (.seq (.seq (.seq (.w4 89157600644472199 164029987290415594 113788288711328946 154321394307633350) (.w4 53981611108700454 10485739691117786 14707971632595654 157419706205281706)) (.seq (.w4 50596675450507654 286050497760396810 243827709336682778 151084925716202538) (.w4 251289583832734678 264978220178672158 271132981146751949 302800286298475818))) (.seq (.seq (.w4 37515253170113894 45678375455099842 183879496505821522 58619348037341390) (.w4 51159642612107114 286050523530987750 151087554419558902 154466048755304982)) (.seq (.w4 217932007173063166 91699980821272638 243827709355957222 264982824383613470) (.seq (.w4 196688897309481389 211467420039580062 72691043771421238 123221634724071594) (.w4 151367783815123142 51866585706729854 52285705720104382 82966400848037298)))))) (.seq (.seq (.seq (.seq (.w4 286050489170200902 17948743695014870 13307133680747750 251289583832596486) (.w4 305338208048187934 203023175063478783 306181567857100266 51300603412156614)) (.seq (.w4 50596675477243310 218080389774385090 353190209851686 217932007173069586) (.w4 269585440169986606 88885230867259878 195423359278817791 31006789754622150))) (.seq (.seq (.w4 164029987223306610 123078264420631730 234682452679136906 88885067883284534) (.w4 51159642587334218 151087554315886530 91697128948828694 154467620564704230)) (.seq (.w4 243827709342450174 65233829702607334 164003703371275626 106752887502734162) (.w4 195698970725813678 113083613623293614 270607616489098150 34134972182236113)))) (.seq (.seq (.seq (.w4 277363015922682798 277331551038280197 15974501896749178 85503828909692666) (.w4 51159642611583146 17945234505539522 352352824526054 249180282380163858)) (.seq (.w4 218077452166693282 91693254857129986 251295012546480662 4301840341770726) (.w4 306597415213141178 50596675477246150 154466048755310530 243827709354115582))) (.seq (.seq (.w4 91697124420551034 305338208081615846 204423978798195211 106752887574562986) (.w4 157278753999230386 286050514940796398 91029411624977350 15974196713953253)) (.seq (.w4 190210179488874910 151084075388443942 51301415187056626 250726543748302254) (.seq (.w4 154462174546696246 243827709328556830 305337649902061906 123362445229851423) (.w4 14571164192408414 106609688998117498 28080884977437882 197949964159355418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264940325491909118 157278955895201158 51159642582091258 286050489170200902) (.w4 192042438511757814 218080389775429830 269585440169986606 353190209851686)) (.seq (.w4 94618893245684498 269163210359775158 152210203026067690 182044390101813866) (.w4 310258350805030538 95774800820904558 157560422382375986 85218144858342986))) (.seq (.seq (.w4 51864210490459570 51441126171411902 151087554370805698 154466048755304982) (.w4 91134217618915330 305337649736392174 116319918702894471 117873206511339974)) (.seq (.w4 158402282997745638 4293788341046222 271134097875212390 65656029271754746) (.w4 48913580907629882 51300998582968946 311525168782575022 250726608047117650)))) (.seq (.seq (.seq (.w4 17945462280755254 33010382050492890 269585440138264578 92825691735919150) (.w4 285490751845733435 43735216082584726 306462145149865381 26393628722138390)) (.seq (.w4 192037846948841798 4296253750970902 250728446258905502 68758450628432166) (.w4 271562155750529230 271984548648912890 88877409739933890 51301415162808306))) (.seq (.seq (.w4 51722609728751022 77023878651842 12455815364548638 212495696331914) (.w4 123218233115351090 243827709354116314 91693254842062162 251295012609002006)) (.seq (.w4 239469589072093703 13019143254612631 271133015615540502 12599555221294394) (.seq (.w4 197950522301551918 114349340298781190 65656029113289754 157701181267578286) (.w4 52989848406790518 250732565073692082 17944092186187830 265924817947001306)))))) (.seq (.seq (.seq (.seq (.w4 219346816632947942 311525168703411538 251289583880702494 305334591772756502) (.w4 44129317980801714 192042996794458122 91135192459579590 201053009109261806)) (.seq (.w4 219379097891179030 151085363860540073 72418776339157366 158407724777278762) (.w4 177824279882826934 286050506350594350 4299934426006014 218080389831527586))) (.seq (.seq (.w4 269585440169986606 164703606800589286 250731439746257206 27520098797588774) (.w4 72130005105286735 247206122009304615 27514563646791438 30473246337076442)) (.seq (.w4 158407797959887374 239325394085547306 51300998582961518 46938660609787310) (.seq (.w4 243827709324624382 217228315454669418 4295265983466846 250728446258381214) (.w4 91135192459581494 45078000123977198 120685237477769906 74947941750870922))))) (.seq (.seq (.seq (.w4 68788159756961986 105911000940878485 245661853761079202 26393628722138374) (.w4 90850848506188174 85218338102380026 154186648061937074 2047322863243554)) (.seq (.w4 44973068560695806 4299144151893262 250728446258381214 154462174546696246) (.w4 251295012650420562 99017428132726691 271555803540032086 272402637913396106))) (.seq (.seq (.w4 88878131373741046 51301415162808306 51722609743693230 90852184206286786) (.w4 251295012650420562 159143525715615258 117277414079273777 90566843663188338)) (.seq (.w4 72135863461156018 190777269716978906 271135626961422790 81137260238805010) (.seq (.w4 120829952195758418 108438365787853882 66078250151513250 157278955888644494) (.w4 52989848406788630 223457508404562222 0 0))))))))
def a3 : List (Nat × Nat) := [(324,323288367273339299013852939514360235196177072446087179),(310,33617214052948363034231495833104151438148415914029),(1701,411105298870521649980095124389615814934539),(1558,594263208570891205605243330576),(1889,72845197020079059114655760),(1294,2821372331720837076090892339204597484056084522),(2177,1739061377791306245070757394325505435127055136108565036520754330566660),(1939,6085148770251931896392445451386921),(1929,8965444072264557355758835949846586),(1839,7707939609857673055940301298507821),(1587,2367107292982316160696048176018485779054170803698336544284873325626603302203874160123234548699759739628773380)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154321394231353281 75082673888214 16677940022155294 45536018514117918) (.w4 219347491145449478 251289583919763586 223465265318791710 219764502372223593)) (.seq (.w4 218075575078034066 91134152992162730 10490574722402946 267191034503430406) (.w4 37512452758115190 282395283062853878 14568428226414850 94648832194576506))) (.seq (.seq (.w4 65374571419868130 223426314098514946 9923425317355698 217932011689148422) (.w4 154182632446957622 151086231586676102 157982630445650306 269585440169986606)) (.seq (.w4 82684870067947506 77336811119642998 89728878395459002 305332753575518870) (.w4 186268791187607683 41450667158607418 151084620940908126 91135192459579766)))) (.seq (.seq (.seq (.w4 51159642594942446 148698663441080258 250723919482916982 16537048116433018) (.w4 206858241686700034 101543362740683205 16544061699329222 219383878150324226)) (.seq (.w4 26247771510084761 103797241495094282 14713761457444618 148271464573636982) (.w4 43840232283904754 207561929128476674 49329600094477621 115055995587986390))) (.seq (.seq (.w4 71706852528502 27378390534036786 71988919671262454 124345223899711822) (.w4 233835781528161322 71569812647908506 242710528237438386 263254001245159502)) (.seq (.w4 262967999180243414 218213482158162426 148275171077066866 207561929117600302) (.seq (.w4 303503909252172945 41448244897057150 115340881014885374 91695273396603718) (.w4 50596675477248998 2751787832123330 16544688756300758 192044328007304414)))))) (.seq (.seq (.seq (.seq (.w4 65663356333920454 109565399794491891 103905114992480374 200905945145611978) (.w4 157275408137130442 71706641898226 160197563477335346 102108215502377094)) (.seq (.w4 50738413761663862 2751787960436126 2048718727610838 176280290534686730) (.w4 263254001245159838 148132865840972282 251289583880702494 124735736354906598))) (.seq (.seq (.w4 157280106908161494 17240739636874495 73963818721153430 27804177399483646) (.w4 186272196988305770 85217814099203642 50738413662832050 16536738900018590)) (.seq (.w4 262967999180243738 218213482166682106 91694998496415858 250724280116911078) (.w4 242709751045886074 124447977987317230 27940186153622822 14571993176939758)))) (.seq (.seq (.seq (.w4 251291585277665778 85219132688637422 89728878395196850 2752406169393906) (.w4 192044336735394774 65663356333920454 103801360274855691 88178369584235678)) (.seq (.w4 157279999693887070 52285619983026734 89728878395196850 242706323555295894) (.w4 263254001245159502 305332753528984914 308013426280863478 192042614508560954))) (.seq (.seq (.w4 54820024262267078 148697886015554978 263254001245159502 148835208076698086) (.w4 70873405395402 40039826176417074 250724280198305782 211649791070330)) (.seq (.w4 269585440073914426 148276262147918382 17522214694064587 174201303072180286) (.seq (.w4 90427373319555045 51300998682842322 250723919523284398 70873648009338) (.w4 218213482158169394 148275171077066866 242705421707708974 115868471575908726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 8098094415677446 186552860317780566 83815507383488654 82685458512675470) (.w4 2753110591604146 262967999176049110 90852184206803978 40039826176415778)) (.seq (.w4 250724280198305782 211649791070330 269585440073914426 118716596409797166) (.w4 305334780838875594 207518695970477835 160233253349167958 88175513331761566))) (.seq (.seq (.w4 65515313290480486 157278753946015054 51159642581435898 242711305662439362) (.w4 17811326151498710 91132044366381062 251289583767723502 161783379163062758)) (.seq (.w4 26247771510079722 252418609205969310 299282935649733230 157701782468496082) (.w4 269590327755870582 51159642609747954 200164145228488642 8236113077404434)))) (.seq (.seq (.seq (.w4 94789573894933150 93662793574056970 206821201733164034 5840874217603350) (.w4 218213477844975622 242709824060333014 151086222930415734 91135192459579766)) (.seq (.w4 201053009109261806 206853461427554838 86627512592572665 177260333428441954) (.w4 71771096421134 18085306272251926 90850835638583802 243548575178361390))) (.seq (.seq (.w4 122231795046353938 120267938476793126 84661826489617714 51159642612107250) (.w4 18124562419621826 219485144644519137 122231794996156490 269585431459732774)) (.seq (.w4 84655783470631470 286050506350594422 254105252631747338 218816220814314802) (.seq (.w4 75662334040081 36522638972879302 218779258451460882 14575016726824998) (.w4 91694934123282502 192044529955576806 121811966447913494 218820928092705142)))))) (.seq (.seq (.seq (.seq (.w4 78885619314133353 219061626587384190 218922250736569746 240732274856629366) (.w4 251289583880702486 286050506350594422 157277461205555978 258999510576599238)) (.seq (.w4 215974620894670 40041033293824010 18089799008851970 193447408006792366) (.w4 71567785343786278 51159642612107622 16540372402773954 91135162309477598))) (.seq (.seq (.w4 254109203975052782 157277813397325862 36528676490678470 250301625411634350) (.w4 121811777303681098 157281575789988714 269585440169986606 90850659559606774)) (.seq (.w4 45674925476127206 51300852613976262 218080389957223854 243827709329740070) (.seq (.w4 91697124420551034 305338208081615846 113507346551047443 43705752667229370) (.w4 151085183504818802 85219132688632342 250732565073692082 217228315567790134))))) (.seq (.seq (.seq (.w4 251289583880702494 221633800818722022 173884278757985141 310257083880246142) (.w4 235668070408455114 250724280118743238 262548942625804582 102248940232580150)) (.seq (.w4 84655783377308530 286050506350594422 91134152992167990 42193730884017646) (.w4 30473216197987605 187540457848637478 109009819873907254 71569623765025974))) (.seq (.seq (.w4 79098312852914 41869911756052510 250723910894026762 91135192459581494) (.w4 187572601616539118 17243106147238769 15939468683842102 1766432265535718)) (.seq (.w4 155308570926580914 2470510460470130 39476927843468462 14567607826973146) (.seq (.w4 221598522100882390 352391370315346 218079367488674578 269585440169986606) (.w4 83530471880987986 305338710555035042 258466151930827987 28940714))))))))
def a4 : List (Nat × Nat) := [(1056,51989713908673653663703056),(1558,326699986441969959239418592083137570095116),(725,3089655445844308659906974822527944420279409404371144089612),(1138,3488916146552929037455732376838158),(1237,27588140642744838142199681277052193305979542380558),(1474,1477469390208923053566333137900459110459380328701251264526),(58,1753364237842780049720599853021821473239144697572874084356),(1469,51989713823071725639016464),(1554,21924498412778722737375252765112783069728542662670),(324,39880734534474745834314964904519925805),(1574,179609784459631602583187539970828402078107401445548046),(1710,14246903087817340370262193139731050570206667339996876452943968154494812164),(299,326704473012386353445691767882061212762140),(1332,1471340154872796193283593372124450886538271852798673264654),(220,23805271115640515682168149089957883197688496826863784878096408)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116322572843949209 249182249486975290 55523178983916306 109004820517035062) (.w4 187535535805109570 65660800757340858 44121475345351954 359495205192190)) (.seq (.w4 154466834703915038 288729105688762442 251289583770473806 52285620000066078) (.w4 51159642605815966 50738413666240002 311525168782575006 192042614453769810))) (.seq (.seq (.w4 218820928036606150 213711209943993017 359495205192934 154466834703915038) (.w4 95774800818016546 151087554436074154 91135192459579766 85219132688637422)) (.seq (.w4 89728878395196850 305332753575518870 117276189965095042 90565503683331950) (.w4 72274668167041590 51301337865458622 218080389957223854 269585440169986606)))) (.seq (.seq (.seq (.w4 243827709329740070 30509461358844982 57499126171502745 11050914560673374) (.w4 30473353636681438 55521323695279322 118577495302020150 108444756687913374)) (.seq (.w4 288726631800966306 66082107031750482 52285619889836230 51159642605815966) (.w4 50596675450504706 90852184177713090 250728545022447746 217228315567790134))) (.seq (.seq (.w4 251289583880702494 353121489191166 206820415912483602 93772638659486358) (.w4 299284194037405050 151087120515795646 269590327755870594 51159642609747954)) (.seq (.w4 186373370313252802 292103519759697958 57353475025606022 149533965865519094) (.seq (.w4 14574084840298090 94648832193527930 65796809672163398 95779559641777986) (.w4 8937339503187678 359495205191962 154466834703915038 218779236952117538)))))) (.seq (.seq (.seq (.seq (.w4 157278754022954742 269585440169986606 51159642609747954 201053009109262274) (.w4 183842883155200534 91695273430163994 305338208081615846 124315761568188878)) (.seq (.w4 242711116746793534 88313102746034751 41588733130217207 305338006133342678) (.w4 203023217998207051 157274592264921662 50737537494621678 151084389010834846))) (.seq (.seq (.w4 286050506350593486 148415332957756146 5278714715381050 308470708279246850) (.w4 307168981044109921 269585431492498770 181912710692931146 305334591772756430)) (.seq (.w4 286050506350593486 65098782904328783 164592877132257038 229337632201837790) (.w4 218780130130336086 54115293137797538 88318325235320226 51159642581438662)))) (.seq (.seq (.seq (.w4 250723927929462722 308989660587954298 34698102567798306 90852184320183662) (.w4 148697181593862294 269587458860714486 90426002197422566 113927484360951878)) (.seq (.w4 41594398456090734 118719826277109114 206821399263778526 56651638801630170) (.w4 201053009109256178 151084389010835990 286050506350593486 250728373140790002))) (.seq (.seq (.w4 16536816188199034 17811317423408062 91132044366381062 251289583767723502) (.w4 206013928266605030 273807843971894565 299145226096151530 218779945489468466)) (.seq (.w4 242706327858250146 262967999144329302 206817013255610854 119982490711688154) (.seq (.w4 182610096370719474 34700928615124126 181912710692932118 51159642581438662) (.w4 5285689775693762 211649790803970 269585440073914426 251153716719587446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 193903769957896566 156289266443553561 217374142678632974 271136150871676082) (.w4 254805667450652666 109429236315654622 41593844362054850 194999454764043558)) (.seq (.w4 205971309281609574 17804312619452986 211267309207830 263257123656105986) (.w4 148130731468070194 251289583776108666 71566741804091934 50737537518864742))) (.seq (.seq (.w4 201053009109255582 148691851708795414 51300410370232518 195528986638484910) (.w4 272260358565207162 54537432515413954 115758231448389186 158119017179316582)) (.seq (.w4 56648426125332870 181904747787257366 16678824824341966 266348718252688550) (.w4 5424704854754850 92118512478781450 3593713036368218 89724862786633790)))) (.seq (.seq (.seq (.w4 90852184206279630 120266839053762562 91695084598661494 305338208081615846) (.w4 286050506350593898 56410055506987470 27519206426613709 120826666398451054)) (.seq (.w4 278317752862971318 55245290355100970 266348928758516478 2181540783788506) (.w4 71573487550938 217229359101320150 120264897753323574 251289583776107870))) (.seq (.seq (.w4 66781667200010782 90852184384276982 151086231464645682 51159642581443046) (.w4 106012234599571394 121817773288003210 269585431492500234 181904932657629742)) (.seq (.w4 52293294996261326 310581181996795314 173884424757775313 97887675592284918) (.seq (.w4 10771702878243790 44123906364473674 182048848424271930 351845936076426) (.w4 217229359390720102 90851909505456914 269585440169986606 89722186841262222)))))) (.seq (.seq (.seq (.seq (.w4 151084389010842262 51159642581443046 146157602079186882 311139940016525374) (.w4 10775314928966797 282395283074255410 252140296505723138 196547335035358606)) (.seq (.w4 157278758326309062 251289583714242954 82692592591374878 77336811119642998) (.w4 297774070556722618 76070921270003313 135886179038858994 137153366191443746))) (.seq (.seq (.w4 138982493979742022 140249178621153142 134197513861664674 133493843599232958) (.w4 132649444438118354 131664307788648422 130823671018754054 13722332476542986)) (.seq (.w4 34273832729378954 157699068209464866 50596675546583242 54396600517723778) (.w4 89728878394934698 157419585993116122 75177103790074 91698700758226974)))) (.seq (.seq (.seq (.w4 243827709318077414 129552828961197694 127863923153374806 126597247198236198) (.w4 88317573802823170 125330562460749310 125757679804026342 12601436291894787)) (.seq (.w4 266352008316652254 126631250380391374 126601091202354349 149397218444774914) (.w4 41877007175325290 2041241194529242 217228422798442498 287038130014853906))) (.seq (.seq (.w4 65796809654737854 14716561644128066 151367629185941566 91135192459579782) (.w4 54819178086079982 51863665029088674 201053009109255614 148691851708795414)) (.seq (.w4 286050506350593486 305334591922048870 250698146315961922 122058962417948726) (.seq (.w4 194995271464588398 143347130100942658 311107856608854486 251289583776108742) (.w4 84662917428349470 311144131950216626 0 0))))))))
def a5 : List (Nat × Nat) := [(216,189339092203194396524668105365822697936431257670246445),(407,1753364237842780049720599853021821473165357721278035902475),(1056,6346400613167062687760),(2182,594269253642724647319900782637),(1469,82210534762459445021892625),(1554,425889155287098097847593418764),(2191,326703143358462442732216141669688595030033),(2195,51989713908673654536273965),(400,58034785742125817775259693),(2206,326703143358462442732216146182634809434129),(2115,188590803275653491610300856230559089869747563335393284),(899,1739084415156268676822775670617871126330677937894810259420881377869828),(1018,58280156717066),(2210,2152262860155632641257487497811784977124532241)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148698663441080969 310652316323750478 269587458681283094 305334591803688522) (.w4 286050506350593486 119135617591190143 160795305664517186 70435319514342)) (.seq (.w4 143350595882254346 154466834703915038 251289583808488062 66782122466544158) (.w4 90852184384276982 151086231464645682 51159642581443046 311101938431631298))) (.seq (.seq (.w4 73544827509711487 271136344210213830 114071460432775162 91695084493933874) (.w4 201046025475525150 251295012649896470 286050506350594406 310152935201512418)) (.seq (.w4 14567470404149765 184862154956934466 151083379694180878 51159642587335190) (.w4 143347787024375746 269585440138264578 39476927994726958 184056891427848418)))) (.seq (.seq (.seq (.w4 104923660905551149 34275890040343510 201045046203581974 251148631574514198) (.w4 77023939858806 143341241413605406 251289583880702494 243827709328556186)) (.seq (.w4 310680000618766958 181912633352462986 51300410226575822 89724686725875118) (.w4 116149229293085334 99437196819366246 114211794205868446 2181940062131310))) (.seq (.seq (.w4 310122496755302410 92114681202149222 308990876108268158 269585440169986606) (.w4 89721692914517526 181905976287896214 305334591772756430 286050506350593486)) (.seq (.w4 91835847735812687 202315622096506234 147570916720842634 214560612681451978) (.seq (.w4 308145076531170606 151084827214155118 80580439327314294 286050506350593666) (.w4 90852184384276982 3033262958512590 148415715440529538 71397397037206)))))) (.seq (.seq (.seq (.seq (.w4 103908825902554418 104224599175929042 66360708904323006 246926648639163214) (.w4 77056942451529466 286050506350593898 43840232419428814 14713744156729882)) (.seq (.w4 34698102427811926 242711305662431382 70637466620278 250733265244200242) (.w4 246963637018893626 299285963507178481 177824279795272594 104082908244674370))) (.seq (.seq (.w4 157982630451683894 286050506350594350 70637405676110 218213482153975090) (.w4 148275171077066866 218785799648512558 305338014956716450 89724686462292090)) (.seq (.w4 304774750393442966 246929788193802050 201053009172172998 308993693399321110) (.w4 305338014956722930 115025249238323322 11335271474469966 309273798310693858)))) (.seq (.seq (.seq (.w4 71573239985021538 88321503511643570 307159660903342670 5278714715380586) (.w4 148698474623860738 250416628595624438 102389990975151102 252138852493003214)) (.seq (.w4 88315847089914178 108021363196468211 11613901971757810 230882862845337806) (.w4 186409000269187186 251716752538667046 65374571300331990 34698102622456378))) (.seq (.seq (.w4 82685458484236662 54818903176971698 89728878394672546 308993693399327382) (.w4 148415715440532210 17811317423407254 91132044366381062 251289583767723502)) (.seq (.w4 246966643497705958 14571297338628129 88876030993439750 103655155421613250) (.seq (.w4 17812666273043798 218221127179370774 148130731468070202 91695273430159482) (.w4 89728375921253350 305332753575518870 253934988492738690 143341219947282534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120404591433024462 251289583776108742 90852184345217566 291124403728910798) (.w4 90850848500026758 269585440169986606 252139896158133002 14432879230655446)) (.seq (.w4 251289583714239210 2894436693903902 152917184629342619 80716680029609798) (.w4 146163133822997438 269590327755870594 51159642609747954 291962730731478978))) (.seq (.seq (.w4 237675044253928754 281550613248021225 250728304555135102 250301625192354326) (.w4 114071052187671138 291962730710107982 196543039964512578 91693246211363014)) (.seq (.w4 88321001037700070 196584404875418474 66365137015606141 51300852608207730) (.w4 143343870197958062 251289583880702494 205409522191147494 102248592090799158)))) (.seq (.seq (.seq (.w4 14566727584252394 66359720833911618 100559914202106706 206818646148844010) (.w4 151082739822042162 54818812982790518 89728878394672546 77023939856846)) (.seq (.w4 143341241413605406 251289583880702494 243827709318070782 14573585566376422) (.w4 252979120694034642 266351561586181954 217232687700705342 307167104038672438))) (.seq (.seq (.w4 151087829248713294 91135192459577878 311525168800538094 302665029041295491) (.w4 72834225143485066 78042280936803574 97042292885096782 15980106780838450)) (.seq (.w4 157274931377279558 87752407663451110 286050506350593666 16544061637331446) (.seq (.w4 250723919501787138 91554265502522682 28929823925635095 41456409696602874) (.w4 177262519565092250 157278758265885958 51300603426048534 51441126171411886)))))) (.seq (.seq (.seq (.seq (.w4 222021421842898882 148132865840973154 91694998662613534 80399866939775974) (.w4 254103453095760094 224830605218089526 151367779412154338 251289583880704374)) (.seq (.w4 51301286313789682 242706336568116654 2752406169388254 148416999647419350) (.w4 257625356284629643 62841562774569730 166988682905325006 251291585360891138))) (.seq (.seq (.w4 51159642587340270 242706336385277890 2752406169387478 148416999647419350) (.w4 117208650398500318 50461251077740461 242706323650841134 89587436484625630)) (.seq (.w4 259451838379102859 119700500227367126 157276975846068874 71573239923416038) (.seq (.w4 242710528237438386 2750946035933595 167024743593876438 50174020828207337) (.w4 124344837323293442 311948218781733514 251289583776106518 311531748657138206))))) (.seq (.seq (.seq (.w4 220861824696389762 209772737555669290 242706598318768546 35959413985182062) (.w4 305338006133343326 117203672704417870 113648285736443085 14567629486361806)) (.seq (.w4 91978586547751406 34555973488024794 50455654643603702 51300998580998518) (.w4 43847134560191918 250723919501787138 212422778232122 269585440073914426))) (.seq (.seq (.w4 91557404924645494 199216197641733323 91835010256937466 124347886989412362) (.w4 254108641262508026 117165275574766790 157283663094024682 286050506350593898)) (.seq (.w4 148691924843956726 70873609607922 263257123455442226 212585865351290) (.seq (.w4 269585440073914426 305337649736388726 97180105724437155 97325400142973650) (.w4 25825777952561226 82690943219601782 284263858 0))))))))
def a6 : List (Nat × Nat) := [(1788,3033181768584421515848660365336147649389273092),(701,370261446360427774663229547966524828033035),(2074,4868275998483713420995411333849105),(1396,3590412398373058453510667098234897),(1892,32071215810709468492343426039354335249),(1056,774707106099494957),(517,2676330372819806172418164924424837677365698576),(2150,2821370972086771135342351394483792292990107693),(832,326699986441823886244455990313238527320070),(306,21924766021718612376323775447046341896060491112488),(2216,4868204204612740756336297453658128),(2168,68014826709940513926884790383968314899761093560458550441298918163249210831116086842327051)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 148275673787598253 32299758248205042 250723919501787138 92117215455943994) (.w4 93945037528539619 264384397837796238 50174020761752470 307021800855765762)) (.seq (.w4 94233062179538682 65515287311750194 251289583776108742 52285705899411998) (.w4 89728878395196850 242706336386196118 262967999169495510 305338014956716110))) (.seq (.seq (.w4 115165041838329978 28502796963487494 108019546345112962 15976507678855542) (.w4 220855759991931614 250731242202407210 32299758248202362 262967999176049662)) (.seq (.w4 94760631201112550 78044364089657170 164599169436421326 251291585108443554) (.w4 82685858082654750 89728878395196850 262967999154821874 305338014956716110)))) (.seq (.seq (.seq (.w4 90573912194781306 115477319002430274 263256878786219166 148132865840973154) (.w4 222016220576551030 251289583880702494 24141776291733990 93101656129083526)) (.seq (.w4 92255951461091854 295205134889978206 298578247552927754 177824279865794618) (.w4 157276975846066346 51301337877644874 311525168782575022 263257123659651826))) (.seq (.seq (.w4 262967999181688954 148132865840973154 91694998662613534 92291316250254310) (.w4 32020984878275737 264384397980273134 36246751741149638 113646791034996114)) (.seq (.w4 91695273390050510 90713538339740646 71354454579954 263257123455442226) (.seq (.w4 162172840265458150 270013158657950450 199217189752997966 271134583306520834) (.w4 119982061336468534 157422949038358942 51300998643126646 16544061819258286)))))) (.seq (.seq (.seq (.seq (.w4 250723919501787138 211649684118842 269585440073914426 305337649736388726) (.w4 232853143671638586 92262977833077382 157283663233223826 242706336591841782)) (.seq (.w4 16541184169941974 311989145488130050 91412265037535481 260021282293878226) (.w4 97042271606479310 14707555207289278 79730559701156574 89728878395196850))) (.seq (.seq (.w4 16544061691339414 250723919501787138 48485084931366202 91132044366381062) (.w4 251289583767723502 119528389308654054 251291585352111366 286050506350594034)) (.seq (.w4 93107420173861723 30197771433482702 151084526572999026 52293295106625910) (.w4 286050506350594266 151935702118013682 191336264109331442 151090466496646586)))) (.seq (.seq (.seq (.w4 58625391143883126 242710528237438386 250723919549506278 305334518758055226) (.w4 224939174653527518 314062218682499906 313777020010959074 275641464324557398)) (.seq (.w4 90850848526639834 286050506350594266 212585879902962 269585440073914426) (.w4 89587080087670902 250723919549506278 305334518758055226 181489763991331555))) (.seq (.seq (.w4 90850848500030466 51159642607001070 231874599798939586 305339501074647538) (.w4 287465444723434211 209770087649710570 157274931377281470 148698663441074710)) (.seq (.w4 262967999154821874 148415715440525390 148132865840972282 91694998662613534) (.seq (.w4 314205962832649190 263961931978938815 157278753991629818 30758632869698290) (.w4 287459161378851810 41450963706124750 232850619178096378 66501188620588018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79732587072004834 286050506350593898 148691924843956726 70873609607922) (.w4 263257123455442226 218213482182545530 148275171077066866 311953961105164846)) (.seq (.w4 93943169199678179 287459161177393702 252280359821974750 151084427557148594) (.w4 90850865685664130 77336811119642842 242710528237700538 218213482182548794))) (.seq (.seq (.w4 148275171077066866 238236194703608366 151089384057015501 269587475896930690) (.w4 286050506350594266 162206576044972479 158403382493122650 252274754699465578)) (.seq (.w4 21463246745964958 242566109914925654 231865873356628274 15976507533103250) (.w4 90283886920144970 51301337945280710 311525168782575022 16537030829869586)))) (.seq (.seq (.seq (.w4 263257123455435670 211649550028922 269585440073914426 35121672094158966) (.w4 157699128329570874 305338006133343210 91409894404165767 315330277719739306)) (.seq (.w4 251996986434068034 157841892957162118 77336811119642842 242710528237700538) (.w4 148132865840973154 91694998662613534 272580599890123750 124062859883387713))) (.seq (.seq (.w4 177824279985719646 119560278143994026 84658399012394302 286050506350594350) (.w4 212586093943538 177263391469541434 91698700758227110 245488467150314470)) (.seq (.w4 93107497373074234 275639896670937066 272545252388575702 311954231675916422) (.seq (.w4 79732604105593218 51582649614402994 148698663623919030 263257123659651826) (.w4 262967999154819194 148132865840973154 91694998662613534 311982535572921318)))))) (.seq (.seq (.seq (.seq (.w4 55239496474106269 124344837367728298 157278758326704474 66781667200010774) (.w4 311523974562514434 1485777590095994 181905911921049602 51300410370232518)) (.seq (.w4 165129848067524014 295901056832571954 51301337883411166 312367360329713070) (.w4 148132865840972894 91694998662613534 5284744794151910 250723919501787138))) (.seq (.seq (.w4 238237912740863290 90425350410669269 56228292453406066 78044364270147926) (.w4 269590327755215050 51159642609747530 286050489170200066 71354665208338)) (.seq (.w4 286296952682650930 74523560307662358 109849271283943162 157278758230885950) (.seq (.w4 64677103143162238 62277899865622146 51582649614927298 11899724703532470) (.w4 252133901217896182 262967999144335818 148415715440525390 107321704440563263))))) (.seq (.seq (.seq (.w4 65093053533718078 181910610423124342 286050506350593486 250724198580691682) (.w4 34698102472252730 300835888353181846 71569478455494 148132865840979250)) (.seq (.w4 91694998662613534 311947338315930598 115441641875114514 115339798484295574) (.w4 252136156336031294 11901850726110966 157278753916787146 286050506350594350))) (.seq (.seq (.w4 148691924843956726 148132865840978674 91694998662613534 39337113695230950) (.w4 250723919501787138 88317303270350138 193165760367010466 109430361558417766)) (.seq (.w4 316175540112395714 15980381540520534 298293894709314002 269585440082432202) (.seq (.w4 50737516044027466 16544061636412830 250723919501787138 181905911814364474) (.w4 179931598 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2168,2687563773817571740031658427435267200530096144),(2122,28580369525959726771201474124547727366),(804,2687480745252917984515818299448185975583645712),(2062,2832539045184468569524943741374082564340793390),(655,344405801846927916387336838264419244318778),(1878,188584683003381171443206955097510285497352612462567440),(2224,188590803063793689301096085327425559009862945551523856),(2233,4868276005135019335436380630786064),(1276,4868276009366259677042893958627374),(1647,4888558418970022027946677905244206),(1653,4888615363607255565167566420287546),(2216,51989713908673654536118288),(1692,328061282063108626411635187226990919131153),(2232,51989713908673655878557741),(1372,123944654182314878585783210305484469859308098816561458882267562722963887595537)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52293294996264305 92121415697237426 314206044442789690 195384714264126114) (.w4 270154381455467218 157703457687278618 79737105335914886 51582649614402994)) (.seq (.w4 80398007402562998 275642125648857370 157699617828314194 91698700820353398) (.w4 51301273448553446 109395998792549806 184580057382984714 165296474494796594))) (.seq (.seq (.w4 298157336417081362 315611602274951074 15976434517348454 56227459167617794) (.w4 89581397820511602 311525168600781174 32299758442978034 2752406169388338)) (.seq (.w4 6267347520003030 148132865840972054 91694998662613534 314621350594681830) (.w4 193201925063254754 218782763107424701 77775498838434 263257123455442226)))) (.seq (.seq (.seq (.w4 314206044290884070 90711206265424362 51159642594939010 311947338321698754) (.w4 252131655111050815 148415333199839234 115484319850731279 251997549110435818)) (.seq (.w4 190913128163120910 88322362750473586 157700966432187042 79730559701684598) (.w4 77336811119642474 89728878395459002 242706336386196118 97012835002031418))) (.seq (.seq (.w4 157278753971708294 115027302172658198 157278753979048326 263083152807365142) (.w4 149115923911082330 14571709733345314 88174065909834478 151091282442655326)) (.seq (.w4 51300852516193786 311525168782575022 39343534804896274 250723919501787138) (.seq (.w4 211649684118842 269585440073914426 305337649736388726 257622872853160610) (.w4 93947296510837094 95639698377213690 305190353772683486 65093053399108214)))))) (.seq (.seq (.seq (.seq (.w4 89727817637103430 148415715440532210 262967999154815226 298718416790725094) (.w4 251289583776113042 263256878890813982 305338006133342458 31736511966123379)) (.seq (.w4 115475493641327746 165864556856808006 108024090588156006 36381463501799750) (.w4 157277035992123218 51159642609753062 242706319206326210 5845135054937046))) (.seq (.seq (.w4 39337113705709818 91559054351597570 89720520521091642 192744541006241115) (.w4 104185949826908486 251291585181324222 286050506350594350 147286886148505795)) (.seq (.w4 221732121485447750 232850619178098982 92113057823137114 311525168600784090) (.w4 250730611041964162 16536923455429946 17811317423408222 218213482182542262)))) (.seq (.seq (.seq (.w4 148275171077066866 311953961105164846 74525832565529819 263960914061363390) (.w4 209771955859032734 97046196974982378 157278754072103526 79729971395234326)) (.seq (.w4 286050506350594074 16544061691333138 250723919501787138 311949172266966330) (.w4 160239235268975834 242702247697127498 148415715440525390 66222844541214734))) (.seq (.seq (.w4 66784475942029814 305334591684420246 286050506350593486 314062552720843426) (.w4 174728377220664526 26952494124567126 113653933613719018 151089383982959814)) (.seq (.w4 91135192459579766 288730364106317294 148691924637386586 286050506350593898) (.seq (.w4 219348895681159830 275636761344120923 301390596295953870 219346481638744818) (.w4 157279247867387918 286050506350593898 148691924843956726 148415715440532210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 305338006133342678 188487787164279458 97180505060872298 181061435293108942) (.w4 93668497254456986 269587475896930502 286050506350594266 263257123455435710)) (.seq (.w4 242704609757565050 71444780354070 147994665808665906 101549173845726846) (.w4 263257123536441718 35115032004726906 157699128329570874 65521325975864298))) (.seq (.seq (.w4 148698676484446298 202631903718351334 204564780530995613 181064205575856354) (.w4 157841892963322190 51301337873058326 17810699214456238 91132044366381062)) (.seq (.w4 251289583767723502 262967999154821594 148415715440525726 93106887487690423) (.w4 119987120767966262 160232433149218242 232850619306156406 288725648240744062)))) (.seq (.seq (.seq (.w4 259876877021025614 157841892963324102 53840316390640150 51159642606994894) (.w4 286050514940790934 242706336591841782 16541184169941974 311953961116041218)) (.seq (.w4 222295595310947547 272826495474535306 65093053358082870 103796996577886402) (.w4 300834075930597230 34698879734194862 157560417980451370 242704536976820758))) (.seq (.seq (.w4 91132044366381062 251289583767723502 32299522017919018 71753912747102) (.w4 263257123455442226 211073743391105510 15695397627306729 41588754884794106)) (.seq (.w4 315047836561377770 51300852552110454 90708049553065390 5277701136519286) (.seq (.w4 262967999180243414 305338014956716110 259878212633825402 315085559104086690) (.w4 157699519114185613 79736014310150518 15736143892383154 123781462151725957)))))) (.seq (.seq (.seq (.seq (.w4 80721275467797078 157560417986614298 79736014397182342 286050506350594350) (.w4 31710717515991570 87048977784701610 314481699550994074 157274622136353534)) (.seq (.w4 74523572069960210 104223864970091166 188385372448688726 103655889639120538) (.w4 41588754884788678 65093053322299982 269587475896930690 51301041520314354))) (.seq (.seq (.w4 51441126171411886 242704566858751938 262967999169495510 305338014956716110) (.w4 311952573793243258 11233429270761602 207665240321493829 315041209311103466)) (.seq (.w4 311952573678950254 148415088386972630 51300852751864182 311525168782575022) (.seq (.w4 117560508156021266 157001908903157006 222580059423183210 28366680598053782) (.w4 25833771145700146 85219330275871254 10914587836089778 157277461182745542))))) (.seq (.seq (.seq (.w4 269590327686795462 80159317690883542 276663447303685570 118854726688513229) (.w4 51300998642864326 251289343377868206 265650450250440174 292667337509249202)) (.seq (.w4 251289583714241934 243548931826846238 108722641282730950 294537696827871606) (.w4 254109809538566113 215543090714446350 280144063189687494 92817200390019014))) (.seq (.seq (.w4 90848030962032818 269585440169986606 286050506350594034 121815728696920566) (.w4 96060317370614070 294537696833638598 74381835185099545 295206221482100614)) (.seq (.w4 72413168134855970 271134497473235114 294637559204224054 294496675516449594) (.seq (.w4 106051738357402054 243549155027523942 157701159763775886 157982630445781194) (.w4 91135192459577878 211494903735328238 0 0))))))))
def a8 : List (Nat × Nat) := [(1475,497675169385849577121360519174),(2232,4868276003925613688773115336040464),(2235,4868276009366222598896715651465261),(86,328061614431038999208136316527148597092368),(1372,28914197869052752099801236172421070893),(1878,328061614370152150874245261728043709603856),(1169,58492116777604058507926433511294345227),(48,596747853213994644640918781980),(1499,3590412398373058539079609841197073),(111,4888558414738634085342886117359644),(2216,774707106099601453),(2252,5172640907346033863727575441440826),(2092,21924498414139852164449607060925213284021657796620),(1502,20594351828036714684756421223828956693234068584288790871434042455300045517889663831931356107700498727202581610512)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 84655783289362297 52990080357172686 62418637353977706 62278393786205602) (.w4 89728878395721154 311949180657017494 195244535068297690 296893314552103270)) (.seq (.w4 282954260354245446 14707555027192370 89721937821106910 91559256108632594) (.w4 16680190626172906 83816615346767014 311524412853001190 51300457506998726))) (.seq (.seq (.w4 157701181364307374 242846179633242598 143350192299773242 123188070606899742) (.w4 62847919529068618 71569623587032014 143349861458576818 353250408073758)) (.seq (.w4 269590327686798098 262406587080154403 158124351610755990 269590327755608262) (.w4 58619347941007846 89728878395196850 290034299061740182 55247773064173909)))) (.seq (.seq (.seq (.w4 285488857814600230 96336350791277302 151227042155271218 56648426125330966) (.w4 51159642587334094 286050489170200066 311949180862663158 211462450763336154)) (.seq (.w4 251289583880702494 296889499715740134 189504568042398534 158127418037308842) (.w4 58618806871855302 89728878395196850 143350651823399574 91698700758226810))) (.seq (.seq (.w4 274341400314846182 123219268117136002 106330211418316310 279719084568543566) (.w4 96341560369547062 27093497704946242 90850663816437810 77336811119642242)) (.seq (.w4 89728878395459002 91559256108638870 91697128859177246 44129429694127078) (.seq (.w4 305336434402328586 172054330470735923 176000542365125134 267620767354653106) (.w4 163051344635306142 169382225209655738 180216718514265798 238341726256304462)))))) (.seq (.seq (.seq (.seq (.w4 34134254958616498 151367783815775642 84655328054677898 85218338125318590) (.w4 82966654261069314 62278883412477346 88744506251216322 143347787085449770)) (.seq (.w4 32582075228815362 212354147614730 66219769347905586 148691924615760362) (.w4 286050506350593898 251289343401593334 269584344802068650 72417281608098278))) (.seq (.seq (.w4 15978186995965067 257060658194875170 123218078547909810 114349340298781514) (.w4 151083379689332586 286050506350594206 311949180862663158 91131898277990686)) (.seq (.w4 41869911756048942 251289343338545162 317685110754450926 150525058767619482) (.w4 282956210172789150 158124609120707398 53836889068736710 74743458891234)))) (.seq (.seq (.seq (.w4 91698700758226974 353121489198054 89299957427936018 66784475942029154) (.w4 89728878395196850 89163488074900118 14571335845217070 114634440218313906)) (.seq (.w4 311949253882876850 17948404333351202 211512334024714 91135192459581490) (.w4 66501188689010158 51300852605979154 311525168782575022 155308575229780807))) (.seq (.seq (.w4 14576030491679314 236512839048036474 92817200398271706 17945376507634502) (.w4 218077112631100514 154182628068760338 91693246205597562 305338208081615846)) (.seq (.w4 311949180862663158 253542310279481898 114076661666221458 96060317332868038) (.seq (.w4 157278955888646922 91135192459577878 92115480087436782 23996529920876667) (.w4 96478462449091370 177830142616996542 269590327755477190 51159642609747530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 284257353246252994 196824274432104177 87471263234331690 56649611550988946) (.w4 151084642329758142 272259078716426687 1338691995765438 10907514064669274)) (.seq (.w4 221171765677068886 27093497884516518 181906075149601466 89581410706065190) (.w4 77197284904997262 58619687241975238 89728878395196850 154323361204079122))) (.seq (.seq (.w4 32582161128952102 13299742268784650 217932007198753174 292529498828637098) (.w4 311526968397993850 251289583880702494 293792957138969062 11754266791447282)) (.seq (.w4 14715749973033422 88744304480289502 98595834140726143 306042054436653118) (.w4 175573480681840134 51300543370562554 148691894755460526 78041495028703906)))) (.seq (.seq (.seq (.w4 269584344953325814 175614708066886118 148694514458630789 17952256860033002) (.w4 92121321175843742 91697914694665382 175614721174739942 295057121454522829)) (.seq (.w4 17946797895779106 1733039720563614 307021517634605382 14575334554932358) (.w4 175573519370879098 56649611605116754 88739524331112950 74743371467306))) (.seq (.seq (.w4 39476927845570590 41872214105325794 311947441337860106 51301338032837566) (.w4 55242176717718958 238872061440892398 295094217164653750 91974158621674817)) (.seq (.w4 49614807299460286 82685857972292182 104921092724002115 249149170705047398) (.seq (.w4 106749829456795978 197949964137204926 80721954081936254 158121125892920254) (.w4 90850848506187974 51301337848153594 218075476514637230 91134152992165866)))))) (.seq (.seq (.seq (.seq (.w4 39484534233177582 243827709355950590 148698676439359610 175613875066184342) (.w4 300515643721586057 146868392267450370 249883050856743714 51159642591533994)) (.seq (.w4 83954621379190722 4292938219982262 114633482521481194 151089134780613118) (.w4 319026019895025134 199218830501681693 106611333966135606 194010182080337402))) (.seq (.seq (.w4 114632696471161886 158127203362474682 53836889068736710 286050506350593506) (.w4 143347787027515894 269585440138264578 16677940212468270 292530310577718438)) (.seq (.w4 311526968397993850 247175573234196966 181628035987345878 157982441408233910) (.seq (.w4 44832072314620438 196826280197037774 15275216736949994 184863434760462854) (.w4 37373106903649434 51159642585502090 2043487540021778 7952662413772086))))) (.seq (.seq (.seq (.w4 14285261169557514 294071989108540554 780685468043854 185426350540784766) (.w4 10913806104592562 51722609724039134 11754589002735554 154466611368501006)) (.seq (.w4 251289583832731934 50173741630949918 113337623298378262 114780666744345482) (.w4 107878293716279138 51159642587336902 352838149545922 11751913224084242))) (.seq (.seq (.w4 154466611368501006 251289583832731934 90847579914439198 164706806658434594) (.w4 113402025263173966 151084582176366557 279716116737231418 154180656755185806)) (.seq (.w4 90850874175849218 217932007162189878 269585440169986606 282636103137956134) (.seq (.w4 218077447860722258 287070118740430826 113372806457265061 236516098982740278) (.w4 284224715730519442 218072748980765182 292527574827080466 196974458))))))))
def a9 : List (Nat × Nat) := [(1864,1551065095039540595268120192427273231981767803147001397293),(2078,328065602155554029520200900539158821707792),(2096,411103306367402240745577734472249284624395),(848,15129645834653846535194139884162220862838416332117608175104777296554622987),(2009,282880769000791121002379021187370195261095152286302253),(1770,77076437433822887919460490),(805,12987084349673233358927),(2039,27587270822472961036545154901666622725036121120813),(1502,10245462291028756489572517855555467904964408222822942611185680)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91693246205597561 305338208081615846 311949180862663158 26529736172017531) (.w4 99299083440557282 121812018018196606 157419706270550426 54820032790335878)) (.seq (.w4 51018999580788130 275641803469292966 122237490204705602 51301247717808590) (.w4 269585590526215598 36776107510534518 226803532693963810 214140015122257870))) (.seq (.seq (.w4 90849766302221462 269585440169986606 122090597956786954 259775537209872582) (.w4 80437730298239901 81983068139228554 65515313102653718 122098470629743830)) (.seq (.w4 152067751750606514 197951007636000990 77905293185321926 96057049014804122) (.w4 157700966496803594 251289583714242934 53841407478532638 51300431635744986)))) (.seq (.seq (.seq (.w4 311525168782575022 211460784521285762 122802312775900383 269590327885239558) (.w4 51159642587334642 287464018777415618 290170127348601206 90566199475242601)) (.seq (.w4 238908348547403170 114216870648286518 252275682465226806 151084406289008162) (.w4 58618892708942198 89728878395196850 91698700758224874 243827709329742822))) (.seq (.seq (.w4 275637010300444727 293652010103407746 42019849192407158 269585440069456070) (.w4 353190427167278 53976375645805330 99578655964594930 29347518215029418)) (.seq (.w4 106330499161328026 151086519289974166 50737537588859258 50878159016756638) (.seq (.w4 352838090301378 252557156398766866 269587269678728574 93801662986620327) (.w4 122938939930249906 91131898217828550 290138000994016750 72411716405072195)))))) (.seq (.seq (.seq (.seq (.w4 151087232220601882 79729971395238886 178428680431142322 122803180335210137) (.w4 178424561806283726 218359657350892137 91131898274976066 25410785397644782)) (.seq (.w4 243827709355951006 42018959060475958 4154597209350990 123078187261172174) (.w4 90850659470740894 286050506350594266 48625796520939498 211297585659914))) (.seq (.seq (.w4 91135192459581490 42017430073482734 288978970796821414 219765077766906702) (.w4 92960863009308790 9926367437852870 353327662432766 217932007166515986)) (.seq (.w4 269585440169986606 114215565045697959 51301247855562950 256187136177407406) (.w4 14571245827595102 88035050916750174 66219017827584490 158127422408429890)))) (.seq (.seq (.seq (.w4 52989307337249154 286050506350593898 148691924843956726 74743365313186) (.w4 91698700758226974 41869911756053478 305337916166045706 14576030342750263)) (.seq (.w4 122662344141504634 157278754152193026 51159642609748502 269585440069459906) (.w4 352391563250222 42437357615946514 122798975502847150 177824279935650762))) (.seq (.seq (.w4 90850848500027854 51159642609748186 269585440069459906 352391563250222) (.w4 219767550700002066 275641464189160022 96620028919220038 151090547990663490)) (.seq (.w4 269585440169986606 51159642607002086 148698663441080258 290173451765621410) (.seq (.w4 109009570882718953 114349426245045006 245101218880752954 123218915930216998) (.w4 77905293210880598 96338545509995754 51301247657251014 32583466862314926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 318700869248287658 46938660377925014 217228315651014666 91135192459581494) (.w4 282643155286433262 143347787085455238 175292133677435470 84797139270048122)) (.seq (.w4 78892027406389662 317859364887660802 315325664821313950 287464018755651410) (.w4 90850848500025822 51159642612107566 154321364042063810 269585440069457974))) (.seq (.seq (.w4 32581276396620334 315358354040487946 87053019255212725 165158378282486386) (.w4 89724759534929722 200059231000502151 275637027487782455 225535310555841194)) (.seq (.w4 295058156715449142 49051926072467334 51301337939511890 143343870197958062) (.w4 318700869192188414 353276127024534 218079367488674578 269585440169986606)))) (.seq (.seq (.seq (.w4 181483943100385814 79736014303857326 283981796697638322 91839837680372005) (.w4 199220694595865142 318559431675806110 283939882360706554 149681412298052062)) (.seq (.w4 27101692655769742 37090261949155918 2042125969457626 217232687700967426) (.w4 154323369935312950 158125021597733150 90850869980631426 269585440169986606))) (.seq (.seq (.w4 82684891514085862 89728878395196850 88744506341532310 284509485194844027) (.w4 122234135760536362 122095197914604054 56654507812524406 181912710692931886)) (.seq (.w4 51300410226575822 91136043044111790 319263355343412718 148695609899948810) (.seq (.w4 216075882573406694 35402399698065770 70383777154370 32300252188055822) (.w4 108726210353889942 62841275039162230 90565469493992986 297879537836428458)))))) (.seq (.seq (.seq (.seq (.w4 157278753971052434 51159642599398374 91552504365129666 90854275828096766) (.w4 283663840518406482 80404934943646182 266066152399900886 75088821076827662)) (.seq (.w4 50738662864133690 80573799145735582 286050506350593666 251289261585271258) (.w4 269585066325248478 294639466047903175 78889347366329314 269585431492497606))) (.seq (.seq (.w4 286050506350593666 81985949056211722 70728626196514718 65093006136772370) (.w4 64673684261636594 85218166329378802 62278883413001650 83958641373152706)) (.seq (.w4 68652378684988910 297455903626560405 118861083234471082 181343490242191626) (.seq (.w4 283516497336798610 283656771002243850 269585440020566390 311949180862663158) (.w4 151088147020059698 51159642581443046 90292050829615042 27099008221124098))))) (.seq (.seq (.seq (.w4 77903738278447694 121668913977693418 90850848500161290 269585440169986606) (.w4 50737516041274954 311949180657010078 211460771515271642 51300410370232518)) (.seq (.w4 44446514426217902 287459955925388237 34414071965753878 90853017400971738) (.w4 311525168578365002 181912723632753170 51300410226575822 154468045947995566))) (.seq (.seq (.w4 2188060351600694 269585440069451878 211467394419460654 14707554170537198) (.w4 307025829607180810 287458005854652586 89721877597980066 88318325270848150)) (.seq (.w4 51159642581438662 143341198725947330 16683845809539614 41877015701036906) (.seq (.w4 91691828952760330 293411998928149478 151084934470896597 79736014310150530) (.w4 181384167686604210 229339444666502557 88602871150742102 282566845598079650))))))))
def a10 : List (Nat × Nat) := [(2017,4077160518602208780634812939075600),(1502,6346400623617389207568),(2012,240948497366613825435498571102931875373073),(1393,42374030924064070718702928344858591370),(487,2843673078415012878200147183459177892206854202),(2014,6346400623617389633581),(315,6346400623617389477933),(1772,72541895577501367872225325),(2084,51989713917691303245611053),(1288,4888558414738707872319180955549726),(2007,91395120248445103751374760529877553851075704745424989926444701727972868002993753154355670419322677776001628667482551708266078214)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 151084530602680157 88743715976185250 217932007304532254 167971676272525414) (.w4 46094300107576238 143341198700253502 251289583880702494 5427900295350734)) (.seq (.w4 181340578242953226 311953295383535762 44407215405998566 122658259576984611) (.w4 51301247855562950 268993148106114478 181348876042052118 56655066305208466))) (.seq (.seq (.w4 181912723632752858 305334591831214542 286050506350593486 106299602024996730) (.w4 287459161201384094 151085428480218150 51159642607001070 23292712695603138)) (.seq (.w4 70728449919880422 65093362608049174 286050506350594034 251295012614772030) (.w4 204670235991805238 290555287152559286 217228315444187334 208227863702212770)))) (.seq (.seq (.seq (.w4 16682106180272898 90850754097119242 91135192459581494 305338208048193514) (.w4 160797320095109283 114210234967591438 196120097586222386 287458005879950754)) (.seq (.w4 66781727224957406 181905972095814134 51300410226575822 2186145062520238) (.w4 181481538976022630 88736118313001826 218079367488668982 269585440169986606))) (.seq (.seq (.w4 32588341409024534 283517025581072394 305334518910359418 274509190542037155) (.w4 87053178245813290 166289617003022502 299842715835501514 54115293137805378)) (.seq (.w4 88318325235320226 51159642581438662 217932007203086274 149397411673342890) (.seq (.w4 311525168710097038 181485696386404646 88736118313001826 218079367488668982) (.w4 269585440169986606 32588341409024534 283517025581072394 305334518910359418)))))) (.seq (.seq (.seq (.seq (.w4 199217399329820834 10633490832757054 106190182407151130 2184169251872222) (.w4 91698700758224874 352009093848038 88317573807414034 198231507833225519)) (.seq (.w4 188379505514715550 149823923324133018 92817200648360998 32581860459223986) (.w4 217228324013933878 44407387234834486 211460771515277178 90850663816432090))) (.seq (.seq (.w4 269585440169986606 79729382786408934 50737516014667186 90714818421523870) (.w4 99261568215224450 211320880181084826 258610119276301618 201466683202013698)) (.seq (.w4 121811227727699982 251289583714247538 51159642783812126 50596675450504706) (.w4 90714818238685122 102809557942737674 305334780903362758 223672038890477434)))) (.seq (.seq (.seq (.w4 31743139271872810 2891743611912874 64390332339002954 258608615984924474) (.w4 163328666458066322 102812461340623614 157560417980455690 91135192459577878)) (.seq (.w4 51301338083171822 311525168782575022 211467596187372050 11470180617982499) (.w4 89163487987598078 89304398155809582 50463101978480974 51159642594937714))) (.seq (.seq (.w4 154321449942327234 243827709329740070 14572980801831290 217228315632536386) (.w4 151084466234398774 91698700758224874 103484032162143206 14573122831586238)) (.seq (.w4 191901713700293442 17950865292856186 143349788396814338 163333296470300702) (.seq (.w4 251289583714242758 53841407478532638 51159642609747406 148698663441080258) (.w4 216072214577750690 239189896252687342 157278753997915286 91135192459577878))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121921149744913902 81137569388369434 28643809306545422 114071052438544566) (.w4 96062147115550546 51301415342248322 239050219887592878 239186172767046174)) (.seq (.w4 36524150842529730 211462876020542314 163330392894539154 305339487980561058) (.w4 37936546531809935 38070888697103682 76908088072554 217096185270311710))) (.seq (.seq (.w4 239049154692055122 102815712649741326 91693246211363014 305338208081615846) (.w4 211467596339022326 163327386417433130 201468808253509762 223987172580985442)) (.seq (.w4 351846074352126 143349788616366658 154466834703915038 27093497886871838) (.w4 91693246205596194 305338208081615846 89728878395196850 211467596187378326)))) (.seq (.seq (.seq (.w4 212162659295072803 121816519000267962 157701881250517894 251289583714242950) (.w4 51301247855561246 311525168782575022 121675970603452946 102809557942735394)) (.seq (.w4 305334780903362758 121920325163227002 122233538815918766 57916957802300934) (.w4 288729105689413822 275636159944657578 79732771576157418 31745033192801714))) (.seq (.seq (.w4 122095816399063570 258751896142419854 91130296345496110 89727581292535278) (.w4 211461213940425366 151086493665923202 167416142829167078 85780888659496330)) (.seq (.w4 276904738518407910 198088103109140550 121815269089417158 91693246211887490) (.seq (.w4 79736014248025062 89728878395196850 121675970603459222 102809557942735394) (.w4 212165489718269818 305334780753552034 151649280270571871 118860563538053358)))))) (.seq (.seq (.seq (.seq (.w4 122239599199718570 228489938793597210 275641348315876750 151089126303665002) (.w4 91698700757963126 80574645466766310 89728878395196850 211467596187378326)) (.seq (.w4 269444783191200290 93523009768851634 160759787553624262 227645612667503570) (.w4 88312840518310234 89729466842681542 206081837126322706 195138989465993590))) (.seq (.seq (.w4 114212979451692210 2471820332959586 122377102500496126 157278754119420782) (.w4 89721744457009686 154464103053724178 13307133680747006 77337531580422)) (.seq (.w4 91697128848824350 305338208081615846 148698676439357794 51159642594943638) (.w4 89163487791259586 14572792004805422 89301692417115314 88174439550751590)))) (.seq (.seq (.seq (.w4 78326268726548062 53836700155969910 51300852541752782 311525168782575022) (.w4 154325109308459538 74743371469094 13299965396719646 251289583832596486)) (.seq (.w4 311952870034316038 243827709347566114 114175691820570978 252275089833137510) (.w4 51301587053383878 311949180838938030 91131898286380922 16685061119614446))) (.seq (.seq (.w4 305336958388338698 103377567261430631 174727982111069790 79732604105986246) (.w4 148697886016079282 16677665234032506 163334082331089670 78745436054422558)) (.seq (.w4 228635490864399526 311953961105164846 103377210768266087 78747956940052806) (.seq (.w4 90850865686057158 286050506350594266 311949180862663158 74743320483706) (.w4 269585440148887582 78787127272475182 147708489008221361 162766690))))))))
def a11 : List (Nat × Nat) := [(75,180358073297923244147389177392054728267136193393958929),(1502,774707107375169581),(1591,85737173310047277048750470486581927940),(1160,774707106099765293),(1624,774707106099609645),(1622,47138245091584986629135786758208126107237033795588),(93,8855446056265854304301),(559,774707106099986477),(1241,559564373239997390996460377639380832261978135025946998497211283444804127824109572)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292106805413876581 96343222474971066 151088662346140530 286050506350593898) (.w4 17948404333221754 221173526649965134 311525168541407006 46940657518711078)) (.seq (.w4 72772005462026 91697451040970782 311952870034316262 228391077244768386) (.w4 81137569435683177 317864244006685270 114212103373394022 2469428226099658))) (.seq (.seq (.w4 102955329188730462 90850848500030466 51301415156909562 311525168782575022) (.w4 154323640488108706 217228315557435446 251289583880702494 228635490864398846)) (.seq (.w4 78743451602461158 274479809859227778 317858909649568426 89446299648335714) (.w4 88180259310733550 191904376685528914 80573807713915078 286050506350593794)))) (.seq (.seq (.seq (.w4 45529125235005306 149397411789864966 228349076751190442 275637212219640394) (.w4 71375957727162 221173526439598110 154468900463646494 154185359524430298)) (.seq (.w4 78743451806534166 91697451040968834 305338208081615846 274509203416582427) (.w4 96766027733075770 87048977823500570 151088215913990542 45529125134995434))) (.seq (.seq (.w4 71376116973574 149538149161703454 27098321118498966 311525168654649534) (.w4 243827709328560422 228634704969666846 269585440169986606 213752029314621926)) (.seq (.w4 101685100994302493 23576641097239254 100557633384415918 266776604594473818) (.w4 103520606841672310 275636997397482070 213709985801243502 149678882407782746))))) (.seq (.seq (.seq (.seq (.w4 92817200545470606 16678781822765246 211108423730078 217938630133743626) (.w4 154182632446957622 311951096280062306 157560422275420290 91135192459577878)) (.seq (.w4 69034283090779630 89728878395721154 149258661658993302 242703304249907410) (.w4 14997666289255382 193731421468298146 91835873480742166 209491198207789406))) (.seq (.seq (.w4 90848932864658494 85219132688631290 89728878395196850 263254001245168278) (.w4 91132048661348358 71706711887986 112382318310268210 78046606035197610)) (.seq (.w4 111397164517236206 242703905634586998 104779388891602151 260296679974573706) (.w4 91698700814060678 51300410138631142 311525168782575022 112523021663931514)))) (.seq (.seq (.seq (.w4 305334780838873002 50037973413698791 34558996971586566 263258978962312318) (.w4 276202120749321338 262967999180244906 14993891060326886 182613851239025742)) (.seq (.w4 214557305337351074 94512918027502554 110275486595879986 260295979786766166) (.w4 51159642581438662 286050489170200086 148415333245061622 5286084791311674))) (.seq (.seq (.w4 211649790803970 269585440074045498 111401390782746738 242703905634586998) (.w4 193451243432746215 196685306561760326 112945272717776374 279299938786678202)) (.seq (.w4 201467718285593590 85218733278044174 50738413662832050 311525168782575006) (.seq (.w4 91132048661348358 83812573867610226 101260702623403142 263254001245166822) (.w4 112386909598188766 69036537748856490 305338208230775538 85506225607188227))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246223682686487614 88313119903653206 316592422549659394 90850668075484118) (.w4 85224217948659182 51864210490459570 311525168782575038 43839888941190266)) (.seq (.w4 2607043246096386 157281550150601534 263254001245161386 11335914676658662) (.w4 110270706431755226 279295540715527210 151085093458479934 112383413784873462))) (.seq (.seq (.w4 69040167058086642 305338006133342358 177541091260669159 111113116958130818) (.w4 189368799705369678 89581024158883350 51300603426050250 51441126171411886)) (.seq (.w4 22307877804253122 166853958357157218 218213482168519190 262830457244684406) (.w4 233275391512611374 91134157449399102 149257064977210862 161222822386142342)))) (.seq (.seq (.seq (.w4 89728173972980958 50455444235035286 276200750671137918 242703905634586998) (.w4 90429327634371083 175714136640528766 112946810198233994 110269851712555498)) (.seq (.w4 43561695140319754 36242907675428386 174306577016230034 217377071861275110) (.w4 112521161718043110 91693246205857994 56655066157751270 51300852522092702))) (.seq (.seq (.w4 311525168782575022 112386918326145138 69040167058086642 43840971052352406) (.w4 90714629421465602 25691374696766694 272823059527046850 161360428955011638)) (.seq (.w4 112942695592302726 157559060795689534 286050506350594350 148415333159864822) (.seq (.w4 32307682555534650 71753912747142 212585865354546 269585440074045498) (.w4 260301653462683762 107736546745977402 242709819810318162 92290714954830198)))))) (.seq (.seq (.seq (.seq (.w4 169942172911078477 207098218595947166 220892652889115718 90853610050489250) (.w4 286050489170200086 263254001245161974 91132048661348358 251289583767592430)) (.seq (.w4 39337113702301738 110270633427402754 94507235723118406 112380415852356246) (.w4 276206638975359730 110802707932186538 280428690570024474 51159642612107822))) (.seq (.seq (.w4 32308760571224002 112380415852478466 69040167058086642 262834928243252454) (.w4 280463948102699202 110551833322785921 249181210205297090 157423438551259154)) (.seq (.w4 51159642612109694 46797996076244930 65516666181189634 92825880541858806) (.w4 260302413691159954 91693284857682078 78891383308617986 92260542630403566)))) (.seq (.seq (.seq (.w4 157281549972474494 249179096017379814 280420237994429526 92260542630403302) (.w4 157281549972474494 226242252625912294 233275584562266938 65516666022200722)) (.seq (.w4 89728375921248894 263254001245168278 276202120749321338 262967999176050602) (.w4 92296629082857958 110831654716644097 98451531934670358 107737994210248066))) (.seq (.seq (.w4 110271019790177734 232295030871886282 2322531514913842 151227041971112398) (.w4 51300603408091670 51441126171411886 250733342498693058 242705228445323386)) (.seq (.w4 5279762752016758 6270843378271326 91132048661348358 251289583767592430) (.seq (.w4 92296629082857958 177264293552786569 51159642609749126 112385660007817154) (.w4 48492493758208754 91132048661348358 251289583767592430 172728806))))))))
def a12 : List (Nat × Nat) := [(490,94568738537517),(1488,86407283967224601265369341661859405830),(1849,774707106099601472),(1867,1080958479307456589),(655,774707107375169613),(1317,4888486607566082659033748682956844)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165859840866063489 185423172089348998 65515313124281334 5845126509955574) (.w4 11478126236861334 276200750462605682 260302009859637498 157281549994101566)) (.seq (.w4 263254001245161386 256781991183491558 250446863938688630 2608705241547738) (.w4 92115501573931334 33707902161329454 250727265036468374 148274350898355514))) (.seq (.seq (.w4 91695273430159482 305338208081615846 69040167201737206 104639235425338531) (.w4 152354243358428242 78041546662809846 85219132688632946 89728878395196850)) (.seq (.w4 91693254788326038 111541900552765950 151083800577377442 305337649902061906) (.w4 197815282542609235 104641022083401782 214976880767599746 50039128668311982)))) (.seq (.seq (.seq (.w4 221173526492283730 110130368179934654 157417760561760074 51159642587335190) (.w4 54396583337331014 89728878394934698 44122407481320086 111260425576055138)) (.seq (.w4 310259218347526618 217228315681164390 91695273393330230 151089920844176358) (.w4 12491725613638118 10766707853827553 88598894068696106 203019382669904798))) (.seq (.seq (.w4 157418301739567486 85219132674740606 77336828300036326 276200729001788858) (.w4 83957352835121434 91131898137611382 111542128271105518 181905310527194274)) (.seq (.w4 52293294996261326 203057740893324722 98312297764166625 221029370081643422) (.seq (.w4 203015354079321758 310259218327341518 51300603444003786 311525168782575022) (.w4 218077447895452774 269585440138264578 353190427167278 111257784274721554)))))) (.seq (.seq (.seq (.seq (.w4 305334591698568354 112246498630599011 269585371435045958 286050506350593666) (.w4 353327889321062 157275416798763794 182651393585383338 71854762128381105)) (.seq (.w4 235809087079123282 182610084484161114 251151599303199858 66641217404996666) (.w4 71565393037428546 51301337847499110 111684704186467758 269585440069459626))) (.seq (.seq (.w4 352146750114350 111257784274721554 305334591698568354 197807439782117731) (.w4 200906151313216050 195840881718269306 110130368331842738 71567003607179278)) (.seq (.w4 83529260607277430 89728878394672546 44121750341231254 12462708750615718) (.w4 112100018745836490 111684665369889882 218079367488675498 251289583776107618)))) (.seq (.seq (.seq (.w4 305334591885347358 160762063668447146 94372231919115242 111539173505436774) (.w4 251472025391141238 231166545209660417 11049132025515118 195838601106624942)) (.seq (.w4 92817488160949426 110130368209422530 65659894774567162 112240709145528126) (.w4 90850663707517554 78463518481253882 54115125541013878 286050489170200086))) (.seq (.seq (.w4 276200729244010998 74743371469090 91698700758226974 352009118227430) (.w4 111257784274721554 151082967218850618 94331293425541606 65796792393473070)) (.seq (.w4 12458353714203754 276200729244011610 91698700758224874 243827709318077414) (.seq (.w4 69036537703107682 110373756705378502 28648546511690666 175995590103342738) (.w4 98311356927779062 37506899534613406 94367911263801678 310264505677322378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111817474275875250 51159642587335190 111684704003628994 143347787085455018) (.w4 269585440138264578 32582075260537390 111541900552766630 151083800577377442)) (.seq (.w4 285521559689961958 42433815410054061 89723509642429246 91131898337370774) (.w4 17951698514812398 243827709358310686 112239287288792450 41732069316168806))) (.seq (.seq (.w4 305334591698571638 94364849085646163 112239660983977798 82690943177266110) (.w4 311531160043193778 69040166950472806 88735366797004998 258186299524620210)) (.seq (.w4 271134140730509806 104643487485989614 245095227216038994 51300998581001630) (.w4 218075476514637230 32581276364898306 50175747356688394 12463696696777234)))) (.seq (.seq (.seq (.w4 110127215695956978 143349844521191238 69036537703107682 91698700758225094) (.w4 98278093712727014 302937802417705866 50173707046425378 305334591891508326)) (.seq (.w4 26813859884009950 25969453446536106 58619936352831682 89728878395196850) (.w4 251289583832731938 352838256888350 92821173300173586 276200729172575634))) (.seq (.seq (.w4 107595809257488738 112246859594663762 69041056110550430 185140450721498274) (.w4 37506873533732662 107593941092600734 89722148195208250 9926367496839830)) (.seq (.w4 6270259262981022 157277547201626118 269585440169986606 111682363209621426) (.seq (.w4 151083800688133282 176809611942240742 33848459210327366 157275283812456050) (.w4 154464098691256710 50173277735551950 33848510655668015 280845083289392582)))))) (.seq (.seq (.seq (.seq (.w4 65093053412087638 39477902861995066 36099215195571102 92119336885617934) (.w4 51300410255286194 218080012000101806 234822030679015426 5418502827741270)) (.seq (.w4 89721194878140426 266770788964180630 143341512251739238 69036537703107682) (.w4 91698700758225094 287991253058132966 89300343691610578 251151874144668790))) (.seq (.seq (.w4 234823233292277606 3593751612297302 266770788964172750 90850852801552306) (.w4 51159642594936450 286050497760396810 276200729244010998 33992478065103142)) (.seq (.w4 1625922147254426 41732069261901830 91695084375183734 305338208081615846) (.w4 225355953706437138 251289583733776138 41870749509028382 157277547225743370)))) (.seq (.seq (.seq (.w4 111675246496252230 151083800688133282 47886281538085350 82690943177266110) (.w4 11478834869634482 151082967271541818 27241084562416102 90848744012972358)) (.seq (.w4 111683926578628018 111541088803692202 91698700758225270 1621567061695462) (.w4 69041056110544034 94365532000911715 5418442787979618 217232687700967426))) (.seq (.seq (.w4 111537867805235254 89722255765210274 91695273430164118 305338208081615846) (.w4 262272304802734743 245342734369227734 209629637915116394 82686046923195022)) (.seq (.w4 242710528237438386 219140107082710 269585440074045498 251012979231232114) (.seq (.w4 55807908698362230 118714835491688866 303923755051586886 212585995373138) (.w4 148128987623397434 60454158032374318 44538846 0))))))))
def a13 : List (Nat × Nat) := [(1786,702388002565604678468805935206077950943236),(2213,11544035466),(490,911158024979590630724438589471),(1743,328065602459792651572187552175691164811296),(339,7255532411577915989718122273584958593692099624539850012001021239345803499525353504813)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 157275983685420365 74663403354296562 115900944532708890 85642461996851658) (.w4 217373828960425398 185707769568631070 65518817913672714 250730550824471026)) (.seq (.w4 45389040444706938 69039862024702722 242705490248014814 262967999180244662) (.w4 91692314203458018 75193782463302174 156576582672261474 251007417411115838))) (.seq (.seq (.w4 91693246211362158 53840316390644710 52990080357173234 286050506350594350) (.w4 43847761585048034 88322092119425026 52145036935759538 72841160501076630)) (.seq (.w4 305332817858994898 156579962760268238 311813141894170647 72838314064287990) (.w4 222020794698107378 43847761497234390 211404977668098 269585440074045498)))) (.seq (.seq (.seq (.w4 305337649736388722 72871613037217418 115061441713870365 43136076787813150) (.w4 89723724448729578 90850848506582602 51300852516849146 242704515501983150)) (.seq (.w4 1485777502280662 262967999146164390 148273603329327610 91694994367646238) (.w4 88315482204216294 52145066999088818 216771138849677974 217375242146349862))) (.seq (.seq (.w4 46379906616465610 50174020652436254 92822938466583298 89021261017450518) (.w4 250723919463652082 39337113935483002 262967999182996726 148273603329328482)) (.seq (.w4 91694994367646238 58900479554558950 7287943463634598 123638671660357449) (.seq (.w4 242706598301475546 263254001245159502 305338006133342678 156579962760267446) (.w4 313212055872766159 35542879567806474 226242146309445170 185706390882945622)))))) (.seq (.seq (.seq (.seq (.w4 65519698351559690 51159642609750390 222020794634543042 39344161869863894) (.w4 212586093674498 269585440074045498 305337649736388722 7252759091545738)) (.seq (.w4 221737992530076359 177824279971045702 89722161183793858 157283701873773714) (.w4 51301337848153594 222020794818037166 17811326151498710 91132048661348358))) (.seq (.seq (.w4 251289583767592430 52145036961718758 7250791852221078 202874535014474439) (.w4 98026888515362330 157276980346036438 89024688479472174 32306660386738290)) (.seq (.w4 58900479352440054 92677051563837094 41588754623956270 262967999182998094) (.w4 185707894327674258 305337649657743174 286050506350594350 15835581218851403)))) (.seq (.seq (.seq (.w4 216806549926647558 65518757753457226 51159642609750390 91134299159076802) (.w4 2752049772436974 12885514059062230 58900002558902742 36241327039914646)) (.seq (.w4 46798047447810818 50182232775131138 313319662906581702 200765482537918678) (.w4 41589459181701706 251289583776113350 52989307441842718 242710528237438386))) (.seq (.seq (.w4 16544688756300758 88322092119425026 156579962753975946 248194165557657806) (.w4 29350756567419942 286050489170202998 32306660538780130 229094764846841858)) (.seq (.w4 118149703668141093 28359482253970758 85642539249107630 93098675541577158) (.seq (.w4 209633997373771202 64676544624396550 51159642609747426 32308760570568642) (.w4 242705060941332482 298968601056186742 14574033285354386 200765534063237594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 313214542455576942 59885392726393038 88314614392751754 52989307275383158) (.w4 311531160043193778 263254001245166322 17811317423407574 91132048661348358)) (.seq (.w4 251289583767592430 147428833873732070 253399112670057326 95918209781269474) (.w4 91695273344435846 89024688479476710 2751787832124054 5285689687874518))) (.seq (.seq (.w4 192041081256869890 35017768244547782 182469806529520173 307588912841690082) (.w4 51300998642862674 50596675450504622 242711305661784002 9789289315245014)) (.seq (.w4 91132048661348358 251289583767592430 90850659559608674 93914222004609510) (.w4 157281803410940458 90850659559611122 152776347470897638 268740843290691350)))) (.seq (.seq (.seq (.w4 308428763456407602 266207920719859154 91695093187413930 64677102994004966) (.w4 54818812982790502 51864210489935266 311525147307738558 263254001245166322)) (.seq (.w4 192044328007304414 34981080633905350 89584189773648246 182469380464548338) (.w4 182469805735910366 157283555722206606 43847134378658350 151087554477228034))) (.seq (.seq (.w4 89729564755855894 92823050344925894 14716458696771498 251289583776113214) (.w4 51300998747458078 50596675450504622 242711305661784002 263254001245159502)) (.seq (.w4 156578480941761758 305332753528984914 34560069652415458 242705065089239662) (.seq (.w4 34692351565406783 308428312502537414 151087554264892950 251289583714242934) (.w4 5285062774557154 305338006133343454 175010379442262370 80718969209031158)))))) (.seq (.seq (.seq (.seq (.w4 51301338032836982 250731242442524078 70530050625658 268321442904513842) (.w4 152492691507322010 185705626579442574 214559646168058894 34976970463055970)) (.seq (.w4 34700808269531398 59041169603234562 251291606705705346 82685458446747042) (.w4 51863819648435634 311525147307738558 148415332957494002 71397393767738))) (.seq (.seq (.w4 92117464564047154 178955628879910226 269590327755213478 51159642611582458) (.w4 107285065132482498 315718750121694174 180501496081877102 206819681308969426)) (.seq (.w4 259309881290333258 82685858082659302 286050506350593754 250723919482915298) (.seq (.w4 70530050625658 256074632651152690 95603853599773046 95917484009398854) (.w4 251289583880704374 51159642609747954 315718793063636930 180501496081877102))))) (.seq (.seq (.seq (.w4 214560243168512466 308708739614314594 251291585325894222 51159642590218542) (.w4 250723919339790274 33706789767549050 90852184339054594 95918059455683787)) (.seq (.w4 113936439416624095 34698102609218038 251291585370592222 51159642611588590) (.w4 70530031493058 152776454844685618 298858532660254526 300688493788465874))) (.seq (.seq (.w4 93945166193557918 242704515382053542 13299991288028118 148273603329327610) (.w4 92115484437711390 86210265152528739 105063273267006038 299423509953973414)) (.seq (.w4 36249079481440138 157275210777960990 51159642609747954 242711305661784002) (.seq (.w4 33714662335650774 17811317423408222 91132048661348358 251289583767592430) (.w4 305332753575514466 308814302375643706 287670690 0))))))))
def a14 : List (Nat × Nat) := [(1112,6346387106221437591597),(1364,72541895563980119535517741),(248,51989603142618279370555437),(2194,2329617735442882510367951681560123179934817355019224973323)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119559337559925321 157279028932320286 82685458448058514 148415332957494002) (.w4 46795719548804410 269588609866727426 51159642611588070 200346151111991234)) (.seq (.w4 254814648080073226 59041208268163866 192037370272877250 89019233932613202) (.w4 263256878777967254 305338006133342358 302102541949833570 165721242267485338))) (.seq (.seq (.w4 242704571216628422 218213482141523258 148134433588711542 156579773960882734) (.w4 311524223706142034 124485072513826943 295909251766618710 124347349951906526)) (.seq (.w4 227933543034982494 4433826027078618 90850848500025842 286050506350594034) (.w4 2751787984161250 219140107082710 269585440074045498 5285324562829426)))) (.seq (.seq (.seq (.w4 262967999176049558 4474275883983334 41448244892997669 91557142864528794) (.w4 115053032121606831 19493201084880630 91695273580366534 242711305661783014)) (.seq (.w4 71706631413050 192041081296330034 188240889846208247 19493205353890970) (.w4 58760858588482330 311525147187814378 250723919482916982 70530050625658))) (.seq (.seq (.w4 192041081296330034 209214330581784310 97041365129960726 207946224579222258) (.w4 41448253416346902 91693735790839470 2751787832122342 43847761497234390)) (.seq (.w4 4442261070092022 262967999169499490 305334780902967778 289571171719681362) (.seq (.w4 313776491838381782 175853701702292734 79730370642775502 51863819648435634) (.w4 71354705577406 269592238941740338 157277796165295158 263360796681247474)))))) (.seq (.seq (.seq (.seq (.w4 80857486204045386 151087464124456866 80574396134527182 51301415183648226) (.w4 51722609743693230 255654198226788290 313916803968336426 206821966232887582)) (.seq (.w4 5284001856953074 156576316282314970 89024486531203990 189125318055502486) (.w4 920564156273649 313915124598901534 207948742457629770 206813874705203754))) (.seq (.seq (.w4 89024688479474038 250723919482921622 32299414883995770 156579773971759106) (.w4 312939371516630354 94231322882286271 269587458654143006 77196056450900454)) (.seq (.w4 156577862732809670 31710687558047058 27093497752781466 62841562826480794) (.w4 313502069037143302 51300998730418438 32301970410767790 192039071212175362)))) (.seq (.seq (.seq (.w4 157278921475167990 242711305633604070 177830928400818895 232859290642617262) (.w4 157283710365008390 286050506350594350 148415333161704178 262967999154822458)) (.seq (.w4 148273603329328482 91694994367646238 192041081296329702 175010083202635510) (.w4 80718728690863110 82685458633658742 242710528237438386 5285689687874518))) (.seq (.seq (.w4 109819542675980290 119984049794385722 81283169035553570 51300788277023094) (.w4 206821146075661742 151086472180729478 88181543447632998 192045869918656970)) (.seq (.w4 263254001245159502 305338006133342358 115483791742247211 298718838925494518) (.seq (.w4 313493350444637286 82690943219339462 89025190953420210 32299414864863894) (.w4 156579773971759106 202847473398125906 90567483687502474 215683076471855082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180501496316495638 64673688493687326 286050506350594350 32306660538780130) (.w4 192039071212175362 157283710515219002 206816219565199714 315718921970981862)) (.seq (.w4 271132689088972702 305198269461367506 91135192449884862 256078171695816174) (.w4 157283710502767214 199188281474228710 312932698249304222 250731242322594414))) (.seq (.seq (.w4 211649791070330 269585440074045498 305337649736388722 206816550373101922) (.w4 49619535197610702 105065961970273262 300834187700669418 313502305189430234)) (.seq (.w4 82690943219339462 89025190953420210 70530031493782 192041081296330034) (.w4 158824554782234358 215682621260761614 185708439753393942 77901010945643530)))) (.seq (.seq (.seq (.w4 70969179607599602 72135717598071310 23857905615706822 94224132936761762) (.w4 89722135480172998 97321242385778782 64677103143162834 82685643153541106)) (.seq (.w4 89025190953420210 263254001245159502 262967999169495510 256078171695811090) (.w4 252273784062418922 311527041413876246 242711116746789218 29069191416029887))) (.seq (.seq (.w4 93951823425241606 157278754119426026 242711305661778454 9789289315245014) (.w4 91132048661348358 251289583767592430 313498615940194790 123924785303560895)) (.seq (.w4 14716115085493034 251289558006301406 286050506350594350 77775705410018) (.seq (.w4 148415332957494578 313499067050302778 28540386538357290 191194611735929609) (.w4 251289583776108742 27093235922307614 287462631446747606 315644862783758822)))))) (.seq (.seq (.seq (.seq (.w4 232719068676558017 242706598562431786 16544688756300758 192045621037301762) (.w4 107286783328720630 14707937467765714 91135192520663326 51159642609753582)) (.seq (.w4 250723919482920898 156579773972025466 312930400503011062 109811296387798354) (.w4 100277447112860126 60170724508109802 269590327693351382 82685643153540910))) (.seq (.seq (.w4 89025190953420210 263256878777967254 305334780851325458 65100397803248087) (.w4 106891958574582498 242704515320189302 78604315180501522 176417781092911270)) (.seq (.w4 49899117079496506 216812949180058198 240595282770075554 41588754605084766) (.seq (.w4 157697225649752654 64670462961586566 82685643157473378 89025190953420210) (.w4 242706323554771606 91698700758227110 148415332957494246 32299758241127738))))) (.seq (.seq (.seq (.w4 262967999182996726 312930400503011062 157283774939731282 296429699720094182) (.w4 25825778035131170 91130296257945886 242711305661783534 78402618727382)) (.seq (.w4 192041081296330034 44693784308425422 252140519821443807 106893328654997262) (.w4 148410398122119542 84343278213077746 115337019629701130 78604513771293091))) (.seq (.seq (.w4 254104183338241234 157277650183719078 79730370827197414 242710528237438386) (.w4 86807871089607574 86765548692379781 315605181312997134 206823306469245482)) (.seq (.w4 311525147187156306 263254001245166322 148273603329327382 91694994367646238) (.seq (.w4 233523457062804454 183876266611770522 151083512838949734 91135192459579766) (.w4 286050489170206190 2751787984161250 305338014861433814 217551202))))))))
def a15 : List (Nat × Nat) := [(2219,61149355864217495546207765121644888070),(2102,53173988119780565385514586999168958480),(1871,25613652698125625772787784305725258290623159837408400832970810),(535,24910445631335933428025170287651557850213189077670263979745422),(1112,774705456832159789),(1659,4868204204310066579574871130898477)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 36390074659968865 157277001627148858 148415332957494002 262967999147613498) (.w4 97747526647325267 103795708029370930 157283547081673574 5277739791224950)) (.seq (.w4 305338006133342458 257626176764548435 254103229648672054 266208612195829806) (.w4 157276881297146402 91135192459577878 51159642599398894 67344432266020590))) (.seq (.seq (.w4 19817531055211970 151084827117556841 91135192459579766 71397614886382) (.w4 309280076615621938 263254001245163894 55522857032262231 73685513456127438)) (.seq (.w4 250587601487338894 309130952060764722 269590327755217390 286050506350594034) (.w4 250731242466249186 33706789767549050 156579773971759106 93100509567812147)))) (.seq (.seq (.seq (.w4 95917484075324394 52004857970889078 286050506350594350 263254001245166322) (.w4 104049644955828226 160094367037071806 91695273576434534 51159642609753062)) (.seq (.w4 148415333180972994 262967999147613498 27661846600524343 151084827041137674) (.w4 91135192459579766 91557142984465902 56930047131162935 152634459929909162))) (.seq (.seq (.w4 174446958115621426 151087202217956838 64677102994002122 91552130696415390) (.w4 180927496938260742 286050506350599142 8374054611228983 62841562975764722)) (.seq (.w4 102671620697293834 227082675563862994 180927496683594294 51306483316097586) (.seq (.w4 311525147307738542 148415332957494002 70637184556346 19813579921497394) (.w4 2745491296425825 103796004437268323 69039397327313650 43844527389348970)))))) (.seq (.seq (.seq (.seq (.w4 183562481880858626 262552418396079482 107318423085582670 41454313556084650) (.w4 36388047495825966 30611552665372587 178252041373688534 27660910197411278)) (.seq (.w4 260864689298278138 213431667524967674 309840008204060586 85219132688634230) (.w4 222022117449205170 148415333180971118 43840928074243386 212586093674498))) (.seq (.seq (.w4 269585440074045498 89587080087670898 251006154685847079 91695273517976422) (.w4 242710025763494886 36381484708698943 261040263291931626 97745357531190817)) (.seq (.w4 225083833382931346 27660910205010990 261007076019732718 60590149717789142) (.seq (.w4 152491909982392774 180782812266303730 151227041946212166 51441126183997814) (.w4 51159642605816110 250723919463653314 39336396675944570 48485085038051330))))) (.seq (.seq (.seq (.w4 269585440139182086 92119199531733106 89583936169121318 213471254212451058) (.w4 65374880648857365 213430267492637726 89580014966868230 77203830528479606)) (.seq (.w4 61715911997326790 89025190953420210 19811595508064918 295481833866071237) (.w4 233563295853647186 242711305661780342 5285689687874518 156579773971759106))) (.seq (.seq (.w4 174168973912801842 148273603329327610 251289583767587358 113927441498573670) (.w4 148415333101411058 305338208048454970 82826762889237335 71144881460152382)) (.seq (.w4 5561890414465374 174167136530923758 51300998582829710 89018615374480814) (.seq (.w4 148415332957495958 262967999147613498 148273603329327738 251289583767587358) (.w4 54120614567545702 250867598938673506 286050489170200286 118713766028971022))))))) (.seq (.seq (.seq (.seq (.seq (.w4 305338208143219442 41588771956492247 36387068224146810 102671474614798162) (.w4 157279647292789854 51300457377629602 311525147307738542 263254001245166322)) (.seq (.w4 262967999154815226 305334591780102102 295448677721768498 242704725795079130) (.w4 101543156832963751 207343659945364070 97321242386306702 95633973061812458))) (.seq (.seq (.w4 2751787840506502 8804126896757718 262967999154815342 148273603329327382) (.w4 91694994367646238 186371871317760998 71572681573730302 286050506350594350)) (.seq (.w4 147844986061167670 71990745216910098 34700808269268522 70580960855392490) (.w4 180358568158627446 89024688541080046 250723919482921622 8796254328655994)))) (.seq (.seq (.seq (.w4 305338006133343166 124454252668588386 252416480149708070 107034371266650458) (.w4 183879956019088714 84655783383081574 286050506350594422 263254001245166322)) (.seq (.w4 71706663125242 218213482146503986 148134433588711542 200732455449332270) (.w4 53834784616417110 286050506350593506 184718212409431146 148130735543885046))) (.seq (.seq (.w4 34700807332660234 88461472251054702 233559473357653974 51300697995149874) (.w4 311525147307738542 148415332957494002 8796271268273466 156579207036076034)) (.seq (.w4 19811595646603462 62841562975767797 302375316329141902 312369911370548234) (.seq (.w4 91695273457944210 286050506350599142 250723919482915298 43839996303315066) (.w4 232259168975257602 103794492790739034 242706598585639650 5282185089843278)))))) (.seq (.seq (.seq (.seq (.w4 262967999180243194 300832400853079147 157278753971705710 286050506350594350) (.w4 156571059409459954 91699980656516410 300093951207218150 185709135518173254)) (.seq (.w4 71569812465978014 51159642600704302 183876296868700098 91699701483642170) (.w4 296044010462452710 311527208843155310 305338006133342458 19499230078272050))) (.seq (.seq (.w4 211044898389693546 250723919547013614 8796254328655994 156579773971759106) (.w4 203160866449228338 89299046635602386 100136752433529246 91695273580372718)) (.seq (.w4 51159642594941926 148276450975358914 148415332957494002 16537047879458106) (.seq (.w4 305338006133343454 89720752353907042 147287161212805807 298574790127456838) (.w4 264382477912445870 183454054292726446 50740475281737362 242711305845278110))))) (.seq (.seq (.seq (.w4 263254001245165734 71569202938106 212585865354546 269585440074045498) (.w4 305337649736388722 312409167293387106 18230527870441505 164632206280170226)) (.seq (.w4 164595385310190025 70588885011468378 89021261228221102 250723919482921622) (.w4 8796254328655994 262967999176049110 148273603329327610 91694994367646238))) (.seq (.seq (.w4 19778395549408230 304349979068373487 104222726603997990 226236936515294770) (.w4 91834052297950214 209634005958855566 157277216574736198 148415333161704178)) (.seq (.w4 46796552797094806 212586093674498 91694994254665786 74669382111037970) (.seq (.w4 62845131995816274 88600646441835574 296049881757322174 36389855873794814) (.w4 157278758320150694 91135192459577878 206806510 0))))))))
def a16 : List (Nat × Nat) := [(2201,500935525126062580250950935457035417026588),(1854,3167048857048030690514815316685941478843957260),(2189,479159780644095187790911336633299603021852),(511,5132046377578451905185467742634042),(1853,386606630352336755902293444125031993016331),(140,6346301511436144738349),(1169,32156403842159801344758013215704935997060461740038),(1659,6346396109569650171949),(1577,68638135348480908604622904034036307422296347392088051116267870694180568582474586644373510)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71566582687275173 242704193180993838 8804126896757718 61159756866846722) (.w4 51300697933945326 89021239802267054 222049175780008598 101551123939000513)) (.seq (.w4 91695273383240294 242710025763494886 16544688756300758 309876790132802782) (.w4 147708488865483689 309834691139018546 222019514734941554 90712438800189902))) (.seq (.seq (.w4 53836889007129138 51159642590217698 242711305661784002 8804126896757718) (.w4 262967999176049110 148273603329327610 91694994367646238 151086472167627750)) (.seq (.w4 182753462287180262 91839477010466382 65378952175883422 252978686968667166) (.w4 91693185990592118 71566599890995742 89018022653135150 103656851838801238)))) (.seq (.seq (.seq (.w4 233593846008321618 91834988601349357 209349855130619330 157276623816561642) (.w4 82684861471071206 242710528237438386 250723919501787138 252242517932445818)) (.seq (.w4 176276442223810122 14574033307375650 106890348067228866 192180731970132462) (.w4 90850848500029010 51159642582091258 250731242259029954 262967999384588410))) (.seq (.seq (.w4 218213482153967894 148134433588711542 206926421060422190 226518050687619166) (.w4 5277739703272602 226561490056445954 254103229659554129 15976434393746270)) (.seq (.w4 178528680145781506 97742780726709126 103654983442696806 71573240072573302) (.seq (.w4 51159642600704302 2751787776942018 16544688756300758 233556630276997122) (.w4 156575066709754418 116566313567199894 303503123159391386 109424662259504442)))))) (.seq (.seq (.seq (.seq (.w4 89722131069084434 157279741895444130 269585440169986606 50596675447096754) (.w4 2751787776942018 16544688756300758 15974527659474946 151090444763732462)) (.seq (.w4 14751570126901602 74528362026961549 89443181507051766 19639281361298194) (.w4 157281842056332954 2751787776936470 8804126896757718 26959254166503894))) (.seq (.seq (.w4 286753236184400326 305339488042815686 23433759285019042 79590105642895958) (.w4 59463506602433690 123641536462259834 316317115362124542 157278955780375082)) (.seq (.w4 79736014397182342 89025190953420210 263254001245166322 90713336391467926) (.w4 19780744627028734 311527208766349270 147850883016663526 178528474145031186)))) (.seq (.seq (.seq (.w4 157700966584484838 2751787778642294 71444664877306 178637494263029042) (.w4 109428437448985174 80714867344088218 316029811998656314 251289583776108742)) (.seq (.w4 51301338049874462 32306660515055022 88878492247719938 300097155054240510) (.w4 254103229648668742 315894937128865106 34838964394599198 157274630740967842))) (.seq (.seq (.w4 82685458650700774 286050506350594074 148415333180967394 19780744696634682) (.w4 311527208766349270 174588020784341478 93663781566221198 58337503563946458)) (.seq (.w4 157699519040128674 79736014310150518 89025190953420210 263254001245166322) (.seq (.w4 233561887072125398 156575066709754418 226552659643146902 123641390374524745) (.w4 16536738859651446 14751570081677314 97041390895044425 16536738859651446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 34877030916489218 115058263568092625 34842181600223998 90850848373016226) (.w4 51159642607001070 148415333180972994 226517810009021754 151090444763732462)) (.seq (.w4 14751570126901602 32163942807571909 109430503241878978 99996723579522242) (.w4 157275949441681058 82684818496756710 89025190953420210 263254001245166322))) (.seq (.seq (.w4 262967999169495510 226517810009016850 151090444763732462 14716385754812770) (.w4 192744541095625695 315224196305194178 242704691546098381 192744541095633127)) (.seq (.w4 174593897653013710 14708130831074938 157278955762817318 51301247855563142) (.w4 242704515501983150 5285689687874518 233561887072125398 156575066709754418)))) (.seq (.seq (.seq (.w4 263918463875228310 100700840700615134 296613835770665714 90850848474467294) (.w4 123680474814417438 289568892182531045 105348313190696966 107312504758801286)) (.seq (.w4 8658347077080342 263955944835449874 315891170507559014 90846647919908682) (.w4 51159642606995814 250723919482920898 12877748865142906 45389177892307346))) (.seq (.seq (.w4 148273603329328054 91694994367646238 123639736823651302 71354650134990) (.w4 15978504637193522 156575066709760494 14188809146270258 89442326788510665)) (.seq (.w4 116745356588816162 243690755829864210 232577274416272914 60728657969220382) (.seq (.w4 251289583711882682 51300998747458078 242706323683214766 263254001245159502) (.w4 15980617703293178 89024486531203990 286753236184404342 305339488042815686)))))) (.seq (.seq (.seq (.seq (.w4 280986941962620347 295901164413324258 89021261221662138 148415332957494002) (.w4 32299522017926458 19780744857059330 311527208766349270 103903224995717606)) (.seq (.w4 97745366167133910 65515154322035722 190632107423666550 93669901949012830) (.w4 100703121181182858 269585440082430850 51159642612107566 71354665213890))) (.seq (.seq (.w4 103977488262307122 242705060913024449 195422478815371551 88602085381966626) (.w4 79448732471724186 152498171872745866 180778375554863346 157699050855143238)) (.seq (.w4 91130321965879670 32299337555446242 92120711275021290 280986941962355691) (.seq (.w4 178526099126291434 103935711096674154 269590327755214266 51300697925683358) (.w4 242704515501983150 5285689687874518 90713336391467258 151090444763732462))))) (.seq (.seq (.seq (.w4 15983023150010722 107039439198522811 295868897388859766 226520498936938898) (.w4 148271464518324598 263254001245166322 16537047879450790 233561887072125846)) (.seq (.w4 156575066709754418 123638371283313302 29069191416024263 242704871812432390) (.w4 106858038064651222 305334780719865654 105344215690415299 192744940352375346))) (.seq (.seq (.w4 104505339884143006 2746964544261034 12877984873254082 262967999144853754) (.w4 315888803810712306 88314416954935798 286050506350593506 101542920472828886)) (.seq (.w4 211404747640250 91694994254665786 269585440181132262 286753236184404342) (.seq (.w4 89025779462115526 29347289563243158 115337668311716742 315892390308806866) (.w4 88318900797376338 51300431634957818 2779649413285294 0))))))))
def a17 : List (Nat × Nat) := [(140,774695008720232493),(1659,4077162994179908322522621817651245),(113,774706556343787565),(1609,53173988119780565828236444768198197276),(878,788224502051479597),(817,1080958477830561837),(721,3189286984974135877837294662321347692329140230),(816,1078521294192875457585734478059134816010488048602463992197885261340676),(19,1301310368919566227251215156685772386582190461614159641214542314736917568262339431524525572809575339859066479536175669252)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 114912981730921669 218213482146499398 91130240510921262 15977478203579886) (.w4 156575066709760494 16537640595169942 70546993512814 305338014956723506)) (.seq (.w4 148412202061863666 295482907603799235 242704665657279018 70529943673814) (.w4 123640982364167474 218213482146496966 251289583767588982 269585440018865466))) (.seq (.seq (.w4 286753236184404342 305339488042815686 254812177390996674 280990974837328518) (.w4 123640982446082986 286753236184400326 16537640585859426 5277834062659950)) (.seq (.w4 250730494851874822 148274350898355514 157278754022690930 269585440169986606) (.w4 12922171549622758 118860563531240941 86204372463723138 291969379426702494)))) (.seq (.seq (.seq (.w4 286755770087052754 269590327663724190 51159642609747954 121671229022871490) (.w4 90852184106143942 287712097363759478 65375043755381918 182469781041781790)) (.seq (.w4 52004857987931110 51159642609747954 311524270957469634 12886798256771446) (.w4 151090578002715259 291158111560601974 122233139372561585 118862298882973210))) (.seq (.seq (.w4 194995516263309582 114068294808707154 56509032982323834 251289583685797546) (.w4 84655783487670814 286050506350594350 121671229022865890 310821979375212114)) (.seq (.w4 12886798262538438 1905971373580923 2470097969021882 204285856792740795) (.seq (.w4 198796991662201630 90846317211095974 2467370800847626 157278753980219602) (.w4 177264081909025358 71766800931450 122235140793897790 92818931467883746)))))) (.seq (.seq (.seq (.seq (.w4 243549004675615254 106048834956234814 151825176357178674 297169674366291345) (.w4 118857441152009366 91693246205854650 64677102994004966 80996883496110066)) (.seq (.w4 51722609743694198 99293435607058914 88314416954934970 286050506350593506) (.w4 53558377554714582 12882279923917462 269126287815282886 294360658203970086))) (.seq (.seq (.w4 26255193176346898 151367972920434774 51301415192826238 51722609740678574) (.w4 286050514940790934 151086493467876106 250301625221841146 251289583880702494)) (.seq (.w4 146446334223551054 37653465240771542 262551524864494038 92818931257773362) (.w4 51301415187056626 99297730741994926 157278753997790958 91135162309478934)))) (.seq (.seq (.seq (.w4 278632711320968686 36527006808610049 70637439094158 90849766058826698) (.w4 269585440169986606 106049410701789666 60592288374917994 53841596255901258)) (.seq (.w4 51159642582092238 305334591901343682 122239577573721019 200763051637674986) (.w4 251289557942076914 52989307441842718 286050506350594350 286755868895158934))) (.seq (.seq (.w4 157274536367295338 297170935798931942 309979826511874450 33568822470975594) (.w4 106055174588140394 151085363912319618 269585440169988470 286050506350594350)) (.seq (.w4 305332753575510382 177688941236096347 306882747066288198 185709135339265198) (.seq (.w4 18369921107561634 250589237773404662 34269687938225010 59041173921008290) (.w4 51301337865457862 50737769427699118 51722609728751006 12886987177533378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143345845701121618 251289583880702494 120267624830795930 30473137801765350) (.w4 195563443933221910 55524626493413238 166566436004233994 120403659331934762)) (.seq (.w4 151083512838949730 50596675447096754 12886987177533378 143347787026339410) (.w4 91131193961938946 305337649736392174 197528184238871482 152495573650835022))) (.seq (.seq (.w4 185711398815992238 103097922074645482 2186776343677746 93521106840001938) (.w4 52004857877564258 51301337865455406 311525147307738542 143343904478527854)) (.seq (.w4 251289583880702494 120267624830795930 266384555594555878 188068753022061217) (.w4 201187918354384426 143349414766248038 184407035500497438 96337759308285326)))) (.seq (.seq (.seq (.w4 273493753959485638 123219427258762606 34269688195389014 218077349029155962) (.w4 217228315508546090 188133635815051242 254103229648672237 151084616563629086)) (.seq (.w4 52004857987931110 286050506350594034 56793334066093799 152634459906967122) (.w4 93100174470354242 185709135443986038 88456249529668618 34269688117533650))) (.seq (.seq (.w4 235670664550489830 151227042133246022 82685857898235694 51301415181289178) (.w4 311525147307738542 154462166058598766 91134152992165866 5426062051188206)) (.seq (.w4 305333651263520778 246187447135703994 101402406186582538 310402158296664674) (.seq (.w4 85219132688634054 218081467775255986 217228315508546090 91698700758224874) (.w4 213857538406063078 2464020615991918 55523135112845866 95493334398345846)))))) (.seq (.seq (.seq (.seq (.w4 90853240796809890 91131898336575490 58237804556525038 60872453662772409) (.w4 201186939074445834 34269688117533650 266345772028986998 51300697989384374)) (.seq (.w4 311525147307738542 154321428570243438 74743371469094 91698700758226974) (.w4 5418666075823078 120267624830797086 120439780170080742 118999385464182253))) (.seq (.seq (.w4 235666919499175070 266489576148376598 151084406186773854 71566599890997622) (.w4 286050506350594350 90852184106148502 120266813081718762 251289583880702494)) (.seq (.w4 62847244069347814 117304879237631274 105907792800319866 117278753946144966) (.seq (.w4 168963143751499946 89720739670199306 268747474749162714 37506667599957350) (.w4 99009864876496290 60307841381108674 84655783377572038 61855687400556918))))) (.seq (.seq (.seq (.w4 80151543706355438 286050523530987386 201043895395224034 74743371467286) (.w4 91698700758226974 353190202383334 177690397092158226 182750388367434143)) (.seq (.w4 168959862475524954 152210705365664018 73819963160204790 103518369145757142) (.w4 34138309401578198 103091354832930490 151090934465235810 85218733274632398))) (.seq (.seq (.w4 50738413662832050 51722609740678558 12886987177533378 74743371469090) (.w4 91698700758226974 352352683760614 177690397092158226 120683566685397407)) (.seq (.w4 5983956774230854 147146806025851574 306878898888053442 9926367496966518) (.seq (.w4 44966948263626038 33009591776380174 150380817566072834 93104800157601962) (.w4 154185359524430946 1321979283990 0 0))))))))
def a18 : List (Nat × Nat) := [(91,94567261642797),(854,774695007445057581),(1928,3126671074473080591820371039031011770338277441017223790608),(1943,38388006936217795801882641),(1892,3033179046325445553811184375246816707355049995),(2205,326704473012356642883752713509038677270544),(1179,212289172601056941017852955966980448377123993496801787456543350788),(1262,774706556343681069),(2151,4868211635879311205604064470867996),(307,2144587431779815777318662909469396771364869252952292424208989220390778593816045164108595585032206)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91135192459576525 105906104708701678 5984922076942534 105907723867848970) (.w4 282674082436129299 306883588853663282 37507861459574298 59887033370610430)) (.seq (.w4 51585089248888498 201046218749052342 91697128859044374 352146767153694) (.w4 88178433891834642 152493726610559962 65515807029531666 51159642609750410))) (.seq (.seq (.w4 251289265948925890 203298378239937082 280560889581079378 60590149560109942) (.w4 100560064409830442 236931581011100878 81277898908961366 151090934457374534)) (.seq (.w4 82686046957277570 50737769417737650 311525147307738526 33009591776379246) (.w4 91131193961938946 305337649736392174 3596538249974714 154462316307481550)))) (.seq (.seq (.seq (.w4 5987379920276835 194856208826305206 37506667380023922 151084556434868826) (.w4 5986498329938454 106333376567643414 250589237773928950 3588872706397042)) (.seq (.w4 90850659421062094 289429867265102118 60029883959283002 157278753996739650) (.w4 74743371467234 120579641404495902 3588872607438237 151084616531510222))) (.seq (.seq (.w4 95809817786517986 253262777575480849 82684861471065922 253364659545376178) (.w4 103093064229651402 95773855950375722 157278754166479982 51159642590218226)) (.seq (.w4 50596675477243630 12886987177533378 217228315557433638 251289583880702494) (.seq (.w4 243827709318070554 302837313249152346 9640807868339325 88454656043974866) (.w4 154180635117161410 106717880341303590 106618115921222950 71569623575104442)))))) (.seq (.seq (.seq (.seq (.w4 51159642612107622 217228315627036610 251289583880702494 254103453094415291) (.w4 119138039951461610 31178986809267730 9640807946977454 151084917157331154)) (.seq (.w4 286050506350594034 31595869074821406 89586062095220914 46094235567856170) (.w4 243827709356736766 218077112833081346 91698700758225186 117976424145165286))) (.seq (.seq (.w4 30612579226683246 76209575615337338 99717164211832942 253262777615846358) (.w4 105629882532828870 60589123137898954 53833676358224334 166007059514853362)) (.seq (.w4 46936225139853786 154325311235751938 211297470843362 243827709322270770) (.w4 91698700758224874 61716161232444390 151090423318119858 310396640187683783)))) (.seq (.seq (.seq (.w4 120547094295938882 151090934454230998 51159642590220662 12886987177533378) (.w4 9926367437854290 211297585659914 251289583741638706 177690397231221278)) (.seq (.w4 154467547645649311 30787264251991423 186374456940758382 90426449764747790) (.w4 161079142923833422 91696643604022262 118574565986866770 247212323045478598))) (.seq (.seq (.w4 115757423850095266 90565499431362086 270292516251570582 118579088755329618) (.w4 65939200624891262 99011561142162490 14567474735814218 95773688382947450)) (.seq (.w4 151084822739094466 52989848406788630 51159642590218542 12886987177533378) (.seq (.w4 9926367556342050 16677940015203638 21751382982067486 91131193961938946) (.w4 305337649736392174 200446032718271418 53841407309710834 286050506350593486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 244815808510927510 43279717827150890 218077348942121578 91134152992165866) (.w4 18369730857896494 34269688169567830 143345845757215950 197491202396195358)) (.seq (.w4 186377648182989982 271136799365204074 37512448463150134 71569623564225130) (.w4 286050506350594350 269585440069454306 352146750114350 114456487960714002))) (.seq (.seq (.w4 93100509314224826 89720709487856550 3588872706399186 60025859538617294) (.w4 151082357417385362 85219072571279346 89018005472741702 90852184106148502)) (.seq (.w4 217228315557433638 251289583880702494 352009113895194 302805470189263634) (.w4 286050506350593506 21788444401013690 266381926912431517 96619199895242333)))) (.seq (.seq (.seq (.w4 88461639745086070 166003546250086098 21746649930078762 157278754166480866) (.w4 51159642590217698 12886987177533378 218077447722833490 9928622211141610)) (.seq (.w4 353250331002166 217932007166515986 91135192459578714 302837313249156590) (.w4 150378206067623169 9640808021164214 7389562252759974 37791157484585030))) (.seq (.seq (.w4 122654561551584666 190068819225939362 65380292283798506 52004857821466998) (.w4 51159642609747426 9928648063786946 243827709321348406 33009591776380174)) (.seq (.w4 106186561867939842 269585440069456070 206079883006380590 17241267972014466) (.seq (.w4 255649804508404310 96194139879970410 114217235694685026 106189246024061502) (.w4 177690319918929238 5418902294299002 143341142627516926 154323369935312946)))))) (.seq (.seq (.seq (.seq (.w4 157278754071711066 91135192459577878 51300431845072366 311525147307738542) (.w4 23855971829645678 121809118759034042 102811765426554678 228770593526191126)) (.seq (.w4 91693246211363014 51307041600248806 286050489170199982 120262952196180450) (.w4 177716656694565642 197251898607996305 269590327669365646 52004857783977378))) (.seq (.seq (.w4 286050506350594350 157279565722755954 305333651048435910 273952103387662235) (.w4 82685248092968094 51863665029612978 81278633538291134 295341348674182118)) (.seq (.w4 189367717348445490 82685458633656910 88884453465064882 90854275828096766) (.seq (.w4 157279565722755954 305333651048435910 55706367978572250 75091711486922121) (.w4 283242293589777762 176133123525123690 90850509193150526 243548940399741486))))) (.seq (.seq (.seq (.w4 915521968603690 58760931551546386 27097388994077334 151082086790794638) (.w4 146335473851371894 32303718196124617 55665402553893766 99292387637527206)) (.seq (.w4 91135192459576966 90714818238029294 177684010381941514 12886798256771446) (.w4 42719060123553114 264663673867800874 122238392162651154 92821800336694858))) (.seq (.seq (.w4 90850857095729350 82691501503482414 89025190953420210 12884912708854422) (.w4 26960547185625350 47367237130358106 236512138762591882 248902836170988206)) (.seq (.w4 48210915669514178 223983714905031958 91559243168157754 91136042795866890) (.seq (.w4 26960972237970926 151084831425232978 251289583776104814 208608231347266022) (.w4 250309274524261762 102809557931982930 96053930915465114 5423610663866))))))))
def a19 : List (Nat × Nat) := [(464,958238436858391158462906376334),(1375,5801031618345377854112842882736139),(218,5152048990365588209183280081526815),(728,869289295814443146),(1403,5531186470003574269189936566588721609653305402),(1892,85738126635294246205613041046429728779),(854,94567261536301),(1262,10345895917298365693990806521840372244045812388106194406080542)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91693246211363769 305338208081615846 120260577079265762 275782381051152862) (.w4 68504571651883978 95493338722672533 151087472793556454 302234638948930823)) (.seq (.w4 94090585229041210 279722507867587102 189365239102375314 58900432112388786) (.w4 50596675484061894 82685458448058514 154186648061937074 68469782633976102))) (.seq (.seq (.w4 77809775346918 251289583832733726 89016854486258618 305338208081617558) (.w4 89726984362956039 90850659551613974 50596675447096754 44123292234489794)) (.seq (.w4 217228315651014666 177688747798108214 311525147053329754 189371608764713502) (.w4 89726168313141827 93523001125835374 46093617114323522 71801156862206)))) (.seq (.seq (.seq (.w4 217232687964815370 177685788707330102 251289583714242758 82692592591374878) (.w4 89025190953420210 177719933482246806 90424551653054737 259451726702120334)) (.seq (.w4 62847562874166822 167833082073127990 90850848500029918 51300998730418734) (.w4 243548991971722670 318287503528395310 251289583743342654 157277873667246622))) (.seq (.seq (.w4 169525100731273414 44271614526817430 493352198543982 292805330248728578) (.w4 243553892348399674 157277860549561286 294502872154738886 232999847788224702)) (.seq (.w4 146163520256410518 251289583714241926 120262900617513502 88318196437949194) (.seq (.w4 12886987150396166 146200384101355894 88317234538947385 146194736090653158) (.w4 271132865182638861 122098852967286522 319271932422331430 146158813210681086)))))) (.seq (.seq (.seq (.seq (.w4 251289583714240986 243549893899520542 305334780753546182 121918310697079738) (.w4 108722177235556186 268746272285461042 122233272532012302 230177130904099894)) (.seq (.w4 296752890605281702 90850668084134446 269585440169986606 52990123301209902) (.w4 50737769449457918 51864309301708190 61153675175069118 51159642590218794))) (.seq (.seq (.w4 311525147206819778 146159019155720722 305334780624834758 149680912990834010) (.w4 36521380418880494 91839322459543490 209634006019149198 26953924388391482)) (.seq (.w4 243550684018181834 251289558006304966 82692592591374878 286050506350593754) (.w4 90705704524646882 146196488510573914 119142291942875817 285771230552728406)))) (.seq (.seq (.seq (.w4 143343904554814890 46092805212807038 68474210621787086 77809775346918) (.w4 251289583832733726 89016854486257722 305338208081617558 28366757907832683)) (.seq (.w4 221173548094136162 92817200398278414 106328317065109354 154183340974084294) (.w4 9926367497097506 243827709354117018 91697128917630978 12881150370192358))) (.seq (.seq (.w4 269585440226085346 85642525392871910 37515261786262966 151084947280040942) (.w4 177684749110151702 91135192459581494 93104799986163182 305337422018053218)) (.seq (.w4 179550311382976994 85642010840209945 223881000813267930 223844119864344845) (.seq (.w4 319554214875832162 150097762006270722 236938311187894450 88174839007484234) (.w4 209630488380901662 59892436402639834 90850869981024454 286050506350594350))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143345841465136058 44966832277102462 68475438841922830 77809775346918) (.w4 251289583832733726 89016854486257722 305338208081617558 78047086183287258)) (.seq (.w4 279723018941406631 27093497884778338 146862483482806970 201749893246423142) (.w4 93804235410702454 151090328950605510 61714984276920854 89025190953420210))) (.seq (.seq (.w4 91552504293565078 218077447781815226 214776546267114 91135192459581490) (.w4 243827709328563694 201720641575129146 106327397973164150 37512696546167666)) (.seq (.w4 95528724973945042 285773626948263777 27100550094193706 180498631368575642) (.w4 209630488380901834 61293875703256026 44123292364506826 143341142627516418)))) (.seq (.seq (.seq (.w4 243834353830402078 151087116281778466 91135192459577878 61715912221466094) (.w4 89025190953420210 120262951918051990 258469243326925354 306035732213598174)) (.seq (.w4 72418446704581478 251290511415249142 84655783289358878 286050506350594206) (.w4 269584353545888406 305334591780752690 23439644678594759 249180943773928842))) (.seq (.seq (.w4 122232984758716494 319272001053204814 58763452723038982 52292204167895398) (.w4 286050506350594422 294637559208411654 243549893813931178 157283650230094358)) (.seq (.w4 228813289765929326 116046140192399709 151082430358162826 85218733424054646) (.seq (.w4 254110264794219954 74810202144179754 122095197952843111 90847017472171194) (.w4 269585440169986606 286050506350594350 243548991995447778 122234178781905662)))))) (.seq (.seq (.seq (.seq (.w4 305334591646273910 59187778377521835 74809304669162246 26959121136289986) (.w4 88877418474048362 269585440169986606 51159642590217858 18228298702725058)) (.seq (.w4 177684560393997618 89019234012958042 151082086885434006 258469758612120038) (.w4 231310864844526958 78041147167546214 66506080486105214 52149357888998790))) (.seq (.seq (.w4 151227256715806374 91135192459579786 71566741603163630 66782306947762534) (.w4 50596675457582594 90706889693791978 52996428483199494 29071020914050482)) (.seq (.w4 271133479348014022 177684560393997618 89019234012958042 151082086885434006) (.seq (.w4 32305125920186854 297456831339498894 52148790770337478 52285705899417114) (.w4 286050506350593754 118853365199604242 89019234012962998 58620400184926870))))) (.seq (.seq (.seq (.w4 151086493540879530 91588590608785894 91552873880559517 18227293694657338) (.w4 157278754111294634 311525147325696534 58657770780295534 27093497924755617)) (.seq (.w4 18225949507259066 151084582389746354 17952686405388822 243827709354117018) (.w4 91697128917630978 293973655896923110 103372512024926449 100841569377262630))) (.seq (.seq (.w4 4292937985368906 223986807337454294 58900445081307638 50596675484061894) (.w4 68469335826702274 77809775346918 251289583832733726 58626134190262814)) (.seq (.w4 89016854486258618 206077662558626454 9359577704630758 14567474680629738) (.seq (.w4 106330211203743866 90707349347699890 9926367497097506 217932007173063166) (.w4 243827709354117018 62226434 0 0))))))))
def a20 : List (Nat × Nat) := [(486,702403952104775567502564755745423677980676),(1897,1020139065009760135549279215756),(1262,788224502051643437),(1881,42373219593012162020278654666487046169),(1706,28581566306983395812054119325014269982),(416,774695008720240685),(2088,33400382889935489531352319544762146848),(650,774706556343951405),(474,123947938918170474483660322856913140717308563724708082112865946436092148580356)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91697128777521181 89728375921253350 52990458509465154 58626134203371894) (.w4 89016854486258618 52285620033364630 66823852165367218 151084951718267861)) (.seq (.w4 29063019531241315 114774469134847298 83811556040575222 143343900073332934) (.w4 161044298900900382 155304108530405454 114631128944935738 66499607860548542))) (.seq (.seq (.w4 154327385550292402 32581031482955830 46092075308089818 269585440163037194) (.w4 177861611790469678 50181451040102541 154464098691252994 91135192459581494)) (.seq (.w4 243827709328563694 91558500242622966 293938901083162082 12881150399547010) (.w4 53841407517592034 286050506350593486 66781950582365967 287180963253520038)))) (.seq (.seq (.seq (.w4 283661207455468074 120265606250438818 305339487979897198 51159642581435898) (.w4 103338540121137090 66783084384558118 89726984530370318 293933038573786690)) (.seq (.w4 17945376280479642 143349788396814338 58624605133936670 90850848500028346) (.w4 269585440169986606 52989259996275174 89025190953420210 177719933482246806))) (.seq (.seq (.w4 157982647565227733 122233126671255963 116040698520084550 23855719501859858) (.w4 171771073137148590 91693246178335930 83535926433618918 89025190952895906)) (.seq (.w4 59464619156376082 19500914703663870 177684792103471786 305334591780758166) (.seq (.w4 300092752738976110 254103452980152390 72974571937140018 287459457464470034) (.w4 79733029323476314 58344418491958706 157274536367295874 157841905866842774)))))) (.seq (.seq (.seq (.seq (.w4 270675602778037742 284363825481189462 171775432558315546 269585431493022082) (.w4 286050506350594266 19493922627979746 177684792103471786 305334591780758166)) (.seq (.w4 122197105714200942 258608762176478566 19493922507399350 102811666651218686) (.w4 88884496422733466 91135192459577878 90714818238029294 151085406975495514))) (.seq (.seq (.w4 305334780778316142 169808625350903419 33285814038763670 70375187087370) (.w4 32440989676150126 289570922448126870 256919044533849482 122231404167502494)) (.seq (.w4 83814622645390726 91130321965878670 157278753997789962 263393835513381418) (.seq (.w4 249323107197190362 254811010135825354 41314924854708474 91693246205857158) (.w4 80574396134525470 83389562528663010 88742418897110466 32440817933550122))))) (.seq (.seq (.seq (.w4 60449682619828998 58338925294454950 12882902727200966 79730310736710114) (.w4 286050506350594406 120269501965213166 32722194069102291 284080606668065810)) (.seq (.w4 27100438417180766 251289558006694810 79730370646443822 51159642609748126) (.w4 243548991788228546 256080087144926150 19493978328204922 121677065649588906))) (.seq (.seq (.w4 305334591780754362 116003865952584046 26532738257854502 203725346488388106) (.w4 254109186739863966 297452309009858562 114068621497146078 96056365920093082)) (.seq (.w4 88737363728729774 84661826340456982 89025190953420210 243549893732934294) (.seq (.w4 58338925346622850 12886798262538438 292390028578816923 175855209108013614) (.w4 91693246211757010 79736014248025062 286050506350594350 121674991414217186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 26953009382757306 12882090862119786 258784727047278966 60731814897453829) (.w4 108723427138149262 50736446538449450 120269690976142750 58338925346622850)) (.seq (.w4 12882090862119786 122198643484856694 292384599627603262 157700073034817722) (.w4 71566986450768078 85219021002180850 51864309274707378 177684749364561342))) (.seq (.seq (.w4 102810515606280970 12885376595592090 294819171810349254 87055338747792777) (.w4 65521708395990418 60731256599284282 82690943157471694 89025190953420210)) (.seq (.w4 177684792274657942 102809557784136646 258749598337401754 305334780753543534) (.w4 80861724110195730 121817167464959378 80574396134527182 51301415183648226)))) (.seq (.seq (.seq (.w4 51722609743693230 118860705327161282 243549253787786330 108721490117200406) (.w4 157277813316848490 121852798615880046 496311418822561 92115166736749866)) (.seq (.w4 96061129131363718 258749598326655750 269590327693349250 286050506350594422) (.w4 243549893938579938 58338925346622850 12882090862119786 265469801767571830))) (.seq (.seq (.w4 258610394298126406 18226391927168150 102809557843119274 243548003961602970) (.w4 91693246211363014 305338208081615846 90705704524646882 59746002865065306)) (.seq (.w4 197246537405664662 19633474532873238 82690943213570550 106089611416503730) (.seq (.w4 26987235880669821 59780045678381933 151084629627308641 122380018691637319) (.w4 258326981114826950 99434778587891958 251291396160561130 286050506350594350)))))) (.seq (.seq (.seq (.seq (.w4 102954920994179319 208080533454784758 59743138972106814 90850659479519998) (.w4 286050506350594350 74743371467234 91698700758226974 243827709318077414)) (.seq (.w4 122659118569393095 51301338032836806 103055183954642350 103338965161418546) (.w4 80719347024863026 251291396110616246 286050506350594350 96621734011633811))) (.seq (.seq (.w4 19633474483325614 51301338032836806 259416839914849710 118997139203098682) (.w4 90709922087244450 118995464350111547 122800122345890646 209209117607134614)) (.seq (.w4 122655961747097934 91695084367185574 275887047174064670 175854650687554942) (.seq (.w4 102952541582327926 71569623480866618 51159642606995814 286050523530987386) (.w4 46092521744957722 212478480418150 106048160664590386 352116485856006))))) (.seq (.seq (.seq (.w4 143347761171995410 91135192459581494 67380845034413550 61017911284538789) (.w4 157278753998707714 61715117619218966 89025190953420210 49477646371359250)) (.seq (.w4 93804488782709930 4151822672232567 47639822603288695 277750172930736394) (.w4 255658488822825794 106330211256565862 178530870544239282 82685707592339654))) (.seq (.seq (.w4 154186648061937074 32581031482954018 353327675015322 212478480423698) (.w4 91135192459581490 65093387409399278 203576804937894942 106611690415526566)) (.seq (.w4 5138754587265722 77619029138149574 286050506350594350 80713115012499938) (.seq (.w4 352116485856006 269585440069458706 67350703105051182 103055183787004278) (.w4 103371751935252122 5140060180646698 169448498 0))))))))
def a21 : List (Nat × Nat) := [(472,596747853287781620935756972062),(1262,94567261806637),(1730,94567261650989),(414,594272880014350603693811400720),(191,85736747369539963802001383342223745028),(424,61661157368089884173631516),(17,497699955907336394777729138704),(1183,594271973246104340834917384220),(753,273616103132703972492200645961497186934829),(573,212532392146865273968850143516705819088454265407381515),(478,273616103132669310171100655313800011456557),(29,1287491324103686408498090203735699344368710797133507876589295343239179),(1292,919015585641252871298665281833256542508832039446713285574978473385512683341840395)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 80713772120740913 90850659607448518 51159642609747406 12886987177533378) (.w4 143347787107208538 269585440138264578 5418666266135086 243553664630064158)) (.seq (.w4 89720970247381478 151083491248903262 286050489170201110 120260577079265762) (.w4 74743371469754 269585440162781214 243449988648208942 93103946353677869))) (.seq (.seq (.w4 99438609865968914 59887041949404566 50743533356910262 51159642609747358) (.w4 12886987177533378 352838171298322 243414804268915474 120260782965328374)) (.seq (.w4 244116747836754887 102952713386134934 242106128865104070 106752604094661430) (.w4 81282919880401362 106330159695858582 82690943219732678 352838053463474)))) (.seq (.seq (.seq (.w4 8937657576135442 19636115958597310 177688511716196894 50596675411447130) (.w4 117839483613421506 109008634589677282 61863444204424050 276063198833903342)) (.seq (.w4 79452099803552466 180782812173503062 106048160853724186 90848786792776238) (.w4 51301337845925282 311525147307738542 143347787107205486 353250366390554))) (.seq (.seq (.w4 217228315454675730 91698700758227722 27094799323700198 33045553649352958) (.w4 180498631368577705 82690943133881362 168154843781203378 168114664370801521)) (.seq (.w4 194435590000808094 151082700944381726 12886987177527830 218077452076782522) (.seq (.w4 91134152992165866 46943621116009966 243827709347561946 8937657576135434) (.w4 22876032010128730 87049089364724406 180504236302862934 94085950960245646)))))) (.seq (.seq (.seq (.seq (.w4 89720730812875306 50596675633483974 286050506350594350 90705704524646882) (.w4 352838171299162 33012259177700114 117729750313894431 50737851205620746)) (.seq (.w4 51159642609747358 122372072936513474 19070752339469154 37093835174645738) (.w4 243827709356736766 243552878853029890 269585440169986606 177681472122719578))) (.seq (.seq (.w4 287706204668629190 62847983796289838 58766111317236386 117730231167290122) (.w4 222860293310714170 252275682354331710 51159642679218374 215815807770562)) (.seq (.w4 33003106405914674 154460220266714910 19070752339469154 177690586041618410) (.w4 353276100805662 218079367488674578 91135192459582218 90849718794919406)))) (.seq (.seq (.seq (.w4 91839248316998118 284926681078893998 151084633753591850 80574396134527350) (.w4 51159642612106722 286050523530987842 318701036799070498 353276127024534)) (.seq (.w4 218079367488674578 269585440169986606 923247321385494 97885785844023358) (.w4 96759422057614047 32165373031811670 151084539252900518 90708083793400194))) (.seq (.seq (.w4 91834052426500699 289716815154454370 75366911527815770 77900036141680962) (.w4 157278754092031978 77619157997258542 286050506350594350 5419387730332178)) (.seq (.w4 16683746804959822 194438566260179714 89020835826696958 8937962399933078) (.seq (.w4 77809775346998 91697906307504158 12885707279244262 208265616409955674) (.w4 180498940606223849 50596675460078478 286050506350594350 208224260110484382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19070752339469154 177690586041618410 353276100805662 218079367488674578) (.w4 91135192459582218 90849718794919406 103478066452566214 289716815035962666)) (.seq (.w4 917772289510186 81281025593903922 93523202876702782 26957162814183198) (.w4 151081966510604830 51159642612107798 12886987177533378 143347787107208538))) (.seq (.seq (.w4 269585440138264578 32582161159883310 243827709347561626 198897529506700042) (.w4 114214598757910198 89720705042942594 52285620033360070 286050506350593506)) (.seq (.w4 177684749110157974 23862362645954814 65943250779442590 246511411151965602) (.w4 99431166546608542 60448578863565770 91131898217173190 17951698514812398)))) (.seq (.seq (.seq (.w4 60489376651871134 5983931042171729 83952310623341402 103093369349013770) (.w4 317858596095988046 14568183508704094 102952541490053946 287182608198732610)) (.seq (.w4 52992464132446982 286050506350594422 352391338464186 18226327236582162) (.w4 218077112833081346 91135192459582218 89016854486261230 243449988498793110))) (.seq (.seq (.w4 13582041735173857 201892666558059946 227924807077009178 252275433246228542) (.w4 89019233932611782 177684749110157974 17948404333351202 353121489191066)) (.seq (.w4 217932007173069586 91135192459582218 18225777756806638 2187780143946502) (.seq (.w4 4161482128427706 143347787026337990 46936255364005890 353327637136286) (.w4 212478480423698 91135192459581490 241019027304717806 114387883411442638)))))) (.seq (.seq (.seq (.seq (.w4 269585057764020777 286050506350594266 104927088375269595 9359225770642343) (.w4 29352242605131082 289711128510928570 155167820505880094 79736791555578190)) (.seq (.w4 287458156107992242 9926702504284358 46091692822954494 217932007202555238) (.w4 217228315449038230 251289583832731626 269585440020564450 37126953584886814))) (.seq (.seq (.w4 199221149721891973 227929093442568242 93520192022183998 243406763897850690) (.w4 7951940839473918 70431037915290 218079367622098954 120265606422666002)) (.seq (.w4 91693246205591918 305338208081615846 269125656460855778 112944624236693554) (.seq (.w4 260161242514132102 151367972679263014 51301415192826238 51722609740678574) (.w4 286050514940790934 71706883722362 7393685270764850 148415333011098430))))) (.seq (.seq (.seq (.w4 157281550005771578 211404815663470 269585440074045498 305337649736388722) (.w4 102529951353996958 112661508517827091 160091734206254218 98450840339029022)) (.seq (.w4 77196331337976738 51159642609747398 242705228490284994 39336521242055030) (.w4 162807407831482370 83811555954595101 183595496081001010 316596919546617110))) (.seq (.seq (.w4 59042573971428954 251289583880702486 286050506350594406 71706916620770) (.w4 250723906455412018 94506282385215610 242705228303897106 12885909342196086)) (.seq (.w4 70160397673204071 38776616382040478 112944838780722922 77202739626313366) (.seq (.w4 51159642604504518 34692991613077986 112803680433931274 162765789355647782) (.w4 2191 0 0 0))))))))
def a22 : List (Nat × Nat) := [(1419,6490846480831644673809118172274713),(774,6021527903922078103986882773008421969658707999),(91,11543855149),(1156,7121231436954408665165),(601,53199193198174938862297152),(547,64160571716675801721857690381204722696820257262098991161630067170241850902319470873763846)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 263254001083423701 112386909598188766 62423280250461866 111402451601393058) (.w4 305330374122871538 61434613296957583 51159642590219170 112388391444750274)) (.seq (.w4 70637185081002 250726719577726258 242704889142907002 5876183412707702) (.w4 94505839830174709 162765643403428006 305334780838874206 88174030472053102))) (.seq (.seq (.w4 89722732354147930 311525147275370434 2324902549454850 34699824754138070) (.w4 112382284069931646 276206638975359730 85504291685761390 112804543706111446)) (.seq (.w4 65375997462256058 4722516340050850 94505294329874790 251289558000800274) (.w4 51159642612112878 286050523530987750 148415333245061602 111402151011228986)))) (.seq (.seq (.seq (.w4 5278048949312242 305338006133343454 60312084791988755 157278753972491850) (.w4 52989259996275174 311531160043193778 35680390530957678 93100509313041486)) (.seq (.w4 112529064593788038 34699485331133854 89726219845042242 51301338032835094) (.w4 311525147307738542 112386918326279126 262967999176056490 12886798262537278))) (.seq (.seq (.w4 53556684416588530 246186687104485838 53553498391905242 5282623045704702) (.w4 250727265140146178 148415088386710842 311525147325698422 110658250771734186)) (.seq (.w4 9643934604400118 37506766313950326 98307826445001330 102527885282052922) (.seq (.w4 88314592917784250 50596675477244438 111684704002973634 143347787045346986) (.w4 269585440138264578 21040557538347566 111397126021906442 305334591646273910)))))) (.seq (.seq (.seq (.seq (.w4 29625530154453494 256077424296009130 110698343290833822 268740486914184274) (.w4 20199254915615058 52004857877832306 62418637353977646 51864210489935266)) (.seq (.w4 311525147307738558 154462788898851942 9928622211143734 3591544221794314) (.w4 143343865655659130 251289583880702494 12882279914212450 101087148353196230))) (.seq (.seq (.w4 65380309491582606 94366932030259790 51300431644262982 111684704186467758) (.w4 91131898237886122 5426062051188206 111541900552766038 151082086885428318)) (.seq (.w4 111922113689493990 310261739566077430 50738413699793866 77024062408094) (.w4 9640700591544350 88180465431938090 143341357458590562 251289583880702494)))) (.seq (.seq (.seq (.w4 352146572249914 104643122322021138 311524279549494942 12886798256770138) (.w4 35680368877735006 93100509383694658 7392130726040554 104641408617743402)) (.seq (.w4 251288604433254074 51301337847236754 111684704186467758 353048562835114) (.w4 157277542807575314 60350516204601710 107597187899790993 37511696755785898))) (.seq (.seq (.w4 60027732195085034 251430608935785538 94365531770130942 51300998515459762) (.w4 50596675457582510 111684704002973634 143347787045346986 269585440138264578)) (.seq (.w4 5418696330906158 111397126021906442 305334591646273910 59611090294702663) (.seq (.w4 51159642582094198 111397117495025602 20486622627955054 210758879469800291) (.w4 87190299376813094 18932604703410578 51301337883412982 311525147307738542))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33994732719901786 110127215861628938 269585440069452358 94365532000815662) (.w4 111679996739783522 151082086996184158 86209422175347174 204421229857541106)) (.seq (.w4 60027964117420778 147144130205779598 18929336216132558 4295622366397390) (.w4 33988268813126714 111260425709223946 151085093319937126 91135192459579766))) (.seq (.seq (.w4 52004858021223918 276206827890352066 316451331825959278 41170270261811570) (.w4 251289583874284882 263254001245162590 276202120749321338 262967999147606382)) (.seq (.w4 66929412994867686 26812443660717126 111119095451421194 216108514630372490) (.w4 93098954711832610 89301378863272174 209634005963707402 262689955860777222)))) (.seq (.seq (.seq (.w4 89726267056524194 71566986416296318 51159642609747406 286050523530987242) (.w4 263252871725386210 276202120749321338 71569207001454 218213482182548786)) (.seq (.w4 148134433588711542 89588729503746606 161221429757446606 161257384001209302) (.w4 27238199659924285 111119095451421194 216108514630372490 93098954711832610))) (.seq (.seq (.w4 180499026523916850 180924438695580690 88314352493595774 51159642609747954) (.w4 111403229026262978 157281550012849466 43840928078044842 212586093674498)) (.seq (.w4 269585440074045498 305337649736388722 28929105528457714 6686892749949406) (.seq (.w4 194710467693314694 110835653346267234 248191666879402782 212868893640428082) (.w4 197249098302163958 157700966433096246 50596675484062090 51159642590218542)))))) (.seq (.seq (.seq (.seq (.w4 90714818238029762 39337156644903022 218213482158162298 148134433588711542) (.w4 148415332957096434 316733151445713882 71706671647358 263257900946627890)) (.seq (.w4 242702191743667294 13344195187249526 112803899416711617 157700966533237026) (.w4 51159642609750410 112522102315098050 91693873170948906 13299836668419046))) (.seq (.seq (.w4 262967999144329282 94513652408583130 157281549920175458 148415333245061602) (.w4 244359968788258106 98447666347705354 147565243063276398 4722516395101090)) (.seq (.w4 34701456808280442 91691953367744578 111403229026261990 112386918326279126) (.w4 12885909204310770 262967999180243094 18793373551927782 200482173699260951)))) (.seq (.seq (.seq (.w4 51300431609398778 255793269422753198 311525147086490686 112386909598187670) (.w4 242702191762022058 31701191477105014 23860662942368518 101263627235170674)) (.seq (.w4 250726603666294418 89721134529712250 112519692868455414 91698507440652822) (.w4 110275628317481958 5287162806338914 276200750673625090 305334780838874206))) (.seq (.seq (.w4 226101682662244718 255793582716034054 110268395506698742 9781798785189218) (.w4 112378886599410910 262976030961768506 148412202061863666 251289583714242934)) (.seq (.w4 89025779567364638 111394115279987350 62002309049392443 231586820685372502) (.seq (.w4 62418963809501754 111537859035334050 104646751569514870 89722844105213402) (.w4 51159642581435898 263249865248284610 266875368469893318 248613250))))))))
def a23 : List (Nat × Nat) := [(791,11543855168),(1145,61149031345663837119480981965825638406),(133,61149031345663837119480981965758529542),(1870,11543855181),(443,6457135124658105753649),(1896,6155355526611072496829035785532426881716175002)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194572363186113645 51441126350455894 39486372476690370 104639467428053002) (.w4 263252880171666530 305334591646277290 142641783486777942 143203008022254918)) (.seq (.w4 144190012982369778 145038161650192786 267757519169982514 145172289193709606) (.w4 143486265411964950 141938101498744802 140389941880754106 137434364463878022))) (.seq (.seq (.w4 136167688392347446 134478786975698706 133071369141161702 131100984172940990) (.w4 129412082883038850 127723181369921106 126456505414782498 273244833793641982)) (.seq (.w4 157699063734803994 82966310653855946 132372337366336930 157419585993117542) (.w4 3312139335962618 125189820677295602 88317487936114942 151226706975196202)))) (.seq (.seq (.seq (.w4 214418144226513074 353048545925450 111684704002972434 111541114658037418) (.w4 151082086885432634 269585440169986606 221278926208700810 131805066722870022)) (.seq (.w4 278875308271671014 227790168487039158 152634459805129690 185708624263580786) (.w4 20620522582905874 53131595220454506 90848744012056026 51301337847498234))) (.seq (.seq (.w4 50596675457058222 111403229026262978 218077443600485478 269585440138264578) (.w4 15130484970555950 111541900552766038 151082086885432634 21078177006297574)) (.seq (.w4 91274147504132513 274091371824745554 272260096494607966 77618698413869202) (.seq (.w4 39483520825625058 81278633498968074 112098953563020174 89725657208788454) (.w4 19917638345363698 21043134500244586 111541088803686934 91698700758225270)))))) (.seq (.seq (.seq (.seq (.w4 12885909161839710 51301338043977926 305337649917396398 165300662119734447) (.w4 61010845837625810 248193938946984862 231443407442349042 90846690918858854)) (.seq (.w4 51300697895798178 311525147307738542 276200729057626642 91134152992165866) (.w4 9929661678558702 263252875957305354 305334591646273910 34137257136521815))) (.seq (.seq (.w4 248193937679680922 98309110764739546 50737752245997578 81276893894608286) (.w4 152493726691558886 90852592256226322 278877627573406802 180498670148720638)) (.seq (.w4 180921234732549218 15131975285410930 111817933978536434 353190212732314) (.w4 218079367488674578 111542888498924078 311525147145081206 151082086990023198)))) (.seq (.seq (.seq (.w4 82692592574340410 185747029825619378 185706201844226193 65518809229363798) (.w4 82686046892398406 111824664066983346 353190212732314 218079367488674578)) (.seq (.w4 276200729187912238 89019860997835874 12885707279245974 185746334277636294) (.w4 22732529632746181 197246968175332466 210194722421808014 50596675454175978))) (.seq (.seq (.w4 51301337847236754 111816929049642414 89019860892452250 251430608884146838) (.w4 276200729041765326 243827709318075550 218077112833081346 251289583776107618)) (.seq (.w4 263250114317322782 82718852054716614 61010845893203557 4719187735284638) (.seq (.w4 185705995692343398 51159642590216790 90714818238029762 143349560867228766) (.w4 251289583832596486 352009328200222 157282177077287698 61757891088154990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 94370612762580545 52285619832554002 286050506350593506 61716749559472790) (.w4 305334591879446894 112243818570483151 90565465046582006 210473886675045458)) (.seq (.w4 89024688628637634 32584128105357974 157277547225743370 263249865015626810) (.w4 210509694072197318 50176340071222385 52285516773918082 77809775346918))) (.seq (.seq (.w4 251289583832733726 157277547255893094 91137030703090782 305334591646277102) (.w4 23858286751227194 183454316301846354 50737662051027770 50457802193307038)) (.seq (.w4 243827709354116558 91697128917630978 111542888498928614 311525147145081206) (.w4 151082086990023198 50631825656979942 254388660293143537 37507427566163766)))) (.seq (.seq (.seq (.w4 52989208503984098 154186648061937074 211297388921114 61716749459724338) (.w4 52285516773920746 77809775346918 251289583832733726 157277547255893094)) (.seq (.w4 91137030703090782 305334591646277102 235066982171483450 45529949829268470) (.w4 150101120706478086 90847253683836878 49617195223286906 4300007577163622))) (.seq (.seq (.w4 101121678623704006 143341297278065642 110127275851979466 52285516773918426) (.w4 77809775346918 251289583832733726 89019865403559014 157282370331812502)) (.seq (.w4 263258790040898654 22730076326429038 171353967388200010 83952319208692302) (.seq (.w4 210756182065482474 246227908973759290 6265698039306954 52285516773918082) (.w4 5420276747403386 71406019871646 218079367622098954 263252875834235666)))))) (.seq (.seq (.seq (.seq (.w4 12885909161576978 51301415398345186 269584220250638878 157278754150882278) (.w4 303226470554247654 90850913043157158 286053474241679662 43840971052352510)) (.seq (.w4 36389958916308994 27379640336352214 195701754765673227 121390660095248982) (.w4 41454313713369638 157982647631154546 262967999170812658 201051089222830410))) (.seq (.seq (.w4 286301436830222870 62140409519347698 163752669842310954 286050583896589778) (.w4 74522705803253555 295625023603281274 81278384412757374 92113306834507570)) (.seq (.w4 36381476218934926 59181932864408422 157560417980713438 125049985241256054) (.w4 16536923322126458 262967999182996050 89024740016458226 150664083423826470)))) (.seq (.seq (.seq (.w4 53694089898037806 286058263245292970 267477873957439135 85503815960169026) (.w4 782351984039570 104219191863085606 19357969749973190 261280201788431638)) (.seq (.w4 157417953871207774 157982647631417718 154041877777682546 85078365146384114) (.w4 83284147007456682 149956943029149021 125049869199548138 201044702825353338))) (.seq (.seq (.w4 34552318292986390 262967999170811542 205691027202220518 261986105289149418) (.w4 19352433380234682 157982647631157738 248614330183260914 263817521221837286)) (.seq (.w4 91694126801029110 116749127648741866 27376712202388034 88455381967111178) (.seq (.w4 263679091251548534 20899785594441186 62137480401977346 90852184170235690) (.w4 81741574994070002 0 0 0))))))))
def a24 : List (Nat × Nat) := [(358,702403952104775567502564755745423879307268),(2032,1409162),(1065,21925022477561317584565055588375634812441289007129),(194,5760590594049177004326629144731660),(1484,1346951609304568429336998510737),(423,3549847580072707817359719086301229),(591,179607683461800455627245728951408433107803496222130183),(239,326699653242438533651691577690894945722393),(580,1007908627813027410579119968595981902844158928962927879435671723660070645777244172)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 88036287653677329 52429711747125438 248614330155338230 81735115547419110) (.w4 242706598372248421 121113866778085695 264482796749790174 60590544697500078)) (.seq (.w4 157276636543125198 271276037964372722 163750754355710434 53694090115614162) (.w4 59611644481570218 104217259261200659 84236425944861486 243126775011412310))) (.seq (.seq (.w4 37650982718742058 251009019296552338 82543965242596082 191618696888520894) (.w4 248614330178933114 9926792639616594 91134118665453578 20908538743689330)) (.seq (.w4 125047992236179926 70530071859322 260964900765113650 157277371077301726) (.w4 8804139869473218 7960986268532738 91134118665453578 148411497693253746)))) (.seq (.seq (.seq (.w4 199358308444774338 115619512621663278 286053744789099998 71569433107186) (.w4 248614330183261490 300269389785178598 76217581312609530 151089418319235502)) (.seq (.w4 68330861878645110 268599933967337782 196684296144789990 199358180682827126) (.w4 27375973449274846 263679091371217270 83676461973700858 305338199638345130))) (.seq (.seq (.w4 196965174121038858 82967813936715154 79025948910095294 9922235688493266) (.w4 54115451911085018 51300362874325150 91129965473372158 81424855683636654)) (.seq (.w4 20339292418672902 151224250232539706 148131014856347854 154748915293950070) (.seq (.w4 5282184972800306 71796840268246 271274203980307762 163750754355710434) (.w4 53694090115614162 88075801501435306 71426231760265161 116604657743890466)))))) (.seq (.seq (.seq (.seq (.w4 124062821147154330 20339829188138182 92117696264344006 88037163856759682) (.w4 163750784408686778 88321052541260326 184159811875311814 154745565238991602)) (.seq (.w4 20908246680014306 62137239883808770 248614330182207274 89588729354327634) (.w4 303784794732988918 286058263160229234 203304043343747826 19351771956316626))) (.seq (.seq (.w4 286053744854770106 262967999150889714 248614330163594762 89022081433018854) (.w4 262130124145860127 90426028935808158 170787285095222734 34692377244668722)) (.seq (.w4 159674959178956886 157278947240642078 148411497693256434 54403064395793714) (.seq (.w4 248614330176964222 52568164256129510 88315022441258946 303784726094648434) (.w4 286058263160228742 70019774960343794 186972603250704934 3175735336182330))))) (.seq (.seq (.seq (.w4 151084389094067078 148411497775174006 248614330176970690 271312313225257446) (.w4 21183751681543389 7957657447105222 35537944534385362 216103978912913422)) (.seq (.w4 78041378995768702 268605654892349982 151369188310982118 148128888847798646) (.w4 154886328477618294 51019858665344482 88737698964249498 90321038639957534))) (.seq (.seq (.w4 241719477539249177 90286803222987502 242710528336269510 82550562066859314) (.w4 92122004291650986 67204352110266887 152068430339573722 57775219564289526)) (.seq (.w4 118713984905053974 99155090426104326 157278762563731786 64529923215399666) (.seq (.w4 89588729501255082 52568164344072694 286050626814544354 298434799886567943) (.w4 286474131902761470 157278947240378698 46802621687337074 51018999778574338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203298296679078810 242706598441328590 248614330163594762 109710681216944871) (.w4 255230787455224886 228073288475153626 12033641608844226 67490031695759870)) (.seq (.w4 50738220417091294 87187838301570482 80011699598723670 35544412990537738) (.w4 152073545780759086 169666908530084382 159671566301202478 151084401777641990))) (.seq (.seq (.w4 263679091242766710 12319059390566702 54403064395792978 62559709856466458) (.w4 248614330182207626 89588729354327634 52568164344072694 271274319943901122)) (.seq (.w4 102677139682396679 219241229303091398 41589034007208301 76634738622007894) (.w4 97744322568063110 34692377153440566 148129064891777110 89724871369101430)))) (.seq (.seq (.seq (.w4 295622011743996386 172757223562746958 93382048892919754 104225251975299650) (.w4 90289788340602926 151367779626191418 242706323563549046 5282184972800306)) (.seq (.w4 71796840268246 64530034690170162 248614330182207626 184157741638033894) (.w4 94196843971413462 157278754058600998 171172562110325222 95596998751355866))) (.seq (.seq (.w4 71849328960019158 76774638598162954 73676665873044214 157417575966115470) (.w4 54396467551998326 248614330176964222 52568164344072694 70530058093530)) (.seq (.w4 148411497833504050 95598278915196446 97324614127785410 169659663075183314) (.seq (.w4 92117571708853306 20907563693312130 248614330182207102 89722882657818194) (.w4 95914846778493406 70530058093530 286053474241682738 305334780784351986)))))) (.seq (.seq (.seq (.seq (.w4 93380158983407747 254280315451934650 195698378991667913 93380352193923670) (.w4 19360813011508986 76913305962353858 89727735933765962 93661908752468646)) (.seq (.w4 70530058093530 286053474241682738 305334780684211314 48913120179100402) (.w4 148127475682579858 95601869275336822 269309342533621214 97466639979058154))) (.seq (.seq (.w4 93661419209036230 271272567603660930 148271752344703182 125049985260788466) (.w4 16536816209432698 262967999182996050 305337568094128426 54641968901851634)) (.seq (.w4 203298151907264454 158121435075903786 242706615621063034 51019248692954634) (.seq (.w4 89019199710763930 303788347672789543 242711116746789062 303825782646312418) (.w4 50740475272174089 268641999079934174 85506221403474533 298441791985098286))))) (.seq (.seq (.seq (.w4 302523226544605742 307587486682651998 151084389124344430 148411497775174006) (.w4 262967999183003586 88348596289216998 151089354021341861 278703072689590646)) (.seq (.w4 95356260668343670 70300490793945802 72693564949075166 97461859734065454) (.w4 93379634996120034 27515601752654122 41589033964602734 177965455346961102))) (.seq (.seq (.w4 10203787968055902 71796958892146 97463057936882994 248614330182209990) (.w4 220148928765172466 91129213985037578 125049980858206658 195944451526168698)) (.seq (.w4 261144798496231662 87898780140374278 286053474241682758 82547422536467502) (.seq (.w4 157281550139721130 73260353493377510 300269919044831902 97461022106258022) (.w4 61580057973033582 61610608116172938 0 0))))))))
def a25 : List (Nat × Nat) := [(435,39881018525342559665697511014192619527),(561,2905801632862967489972034971613330726931281481316411219997),(751,20006455921104630349619378448760242557522213584908),(589,856077460083529082312392098335855522582603325456453129413752688680972),(1308,52896850941165663940911149),(737,594263208423258683681295147036),(246,82210534748946995999809543),(1806,25943951302107704540779507767280132999575588962316),(1380,940872817863784683325091979271),(148,433331003426628032208191234093),(2158,72541895568461179174363153),(1908,42540427933789595631468720712471257212),(627,594264115707707524833406754861),(1783,4077239747066954315201538871894023),(72,180355972300115241875199801467315986790122458081001479),(624,542265192674183295927069179935),(267,328064272887030569342334939973808751370256),(437,27319503948228326727408689526147208942161759019428270502445063)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 251010196090586837 148411497720644178 51019858609381314 54644026304043930) (.w4 203298293641185222 34694979975709002 251008005591603090 157419491520086610)) (.seq (.w4 125052665221812598 70530071859322 62559490809339186 89729466989610410) (.seq (.w4 246088690712548466 4576311505259018 41624381427485154 27657259421469569) (.w4 41594651796507146 3028203242850350 125049783289714694 304207639525265530)))) (.seq (.seq (.w4 62564017764238586 82547422561241590 40750652083471786 87190651546569274) (.seq (.w4 286055428416277954 71754011841878 96898347097595186 201044140030891122) (.w4 242711116746787350 10345874082011143 157841892963715554 248614330156522226))) (.seq (.w4 193310497456293403 148973429825016614 30612081107212386 69601291603484634) (.seq (.w4 118150489704697074 87193078231797182 109430546256038310 3026442460532166) (.w4 120966828412178886 89725768810698070 148131006266544326 286053474241682162))))) (.seq (.seq (.seq (.w4 71796863075462 82544446084029746 90852184325686698 259599549747012070) (.w4 35967157880423802 71706664436830 34552318543469874 63686202665108615)) (.seq (.w4 195560287089920194 108582668352160902 64952350323708958 163472294470290178) (.seq (.w4 157701181180805434 64530034693443966 102669602008271346 125050504795592402) (.w4 262967999144333434 51018978325234954 305334780838878106 64108462390678559)))) (.seq (.seq (.w4 205690366889497850 49332026687034806 33707463918949818 164453561317395202) (.seq (.w4 157982647631417894 83670406127616250 36380737425574386 121111732046074910) (.w4 171913769237678950 70529943670242 53700081370864946 157281550139721130))) (.seq (.w4 68893591534936550 81560215682097106 150803008604800086 189508575168764666) (.seq (.w4 157560430871909566 53699376954016862 85077781011170942 89588729501255082) (.w4 75092179607554526 22026067643894131 83108237909761298 218638215924224506)))))) (.seq (.seq (.seq (.seq (.w4 33709469764226422 271837055121165058 40747039966562390 49330471897080242) (.w4 211787014145278 233414178964838442 157841703950681242 154745569431720330)) (.seq (.w4 201046055489048882 3169305843272214 95918871209509898 5282184972800790) (.seq (.w4 286050330454065154 242709385776006646 181240230684332406 118714345680215605) (.w4 209636647233852630 154886130829824206 70873541053922 102669382959045938)))) (.seq (.seq (.w4 51018978325239506 305334780838878106 75085934870563115 82546241510643126) (.seq (.w4 150662507114335454 163471611449118910 3167703905797958 157277070448724838) (.w4 53692779892382450 89586998445410090 286053474241680150 305338006133342358))) (.seq (.w4 62986057290450186 40746477362290150 88462254026590838 88736667898941882) (.seq (.w4 54395415285010810 88877693197158014 46800053332936150 158126155274454518) (.w4 148411497709244802 45395865141051542 286058263160230086 303503293873228258))))) (.seq (.seq (.seq (.w4 279014207475616374 3166930930043486 16544061611117158 158546486534932618) (.seq (.w4 248614330155337010 125050504853131662 262967999144333434 305334780753544458) (.w4 205268591425724354 81563883765175118 242991492150789886 64812488906181330))) (.seq (.w4 242706323499714290 64530034693440734 73677679407728970 46800053332935638) (.seq (.w4 158126155274454518 148411497709244802 45395865141051542 286058263160230086) (.w4 97461954166819315 72696124848935730 76914697617084794 151087399845037482)))) (.seq (.seq (.w4 59048106170454390 36241430148712079 169661831848594126 39343534717735354) (.seq (.w4 88878496485017214 186970807763142102 51018978102415770 171915654684154778) (.w4 70529943670242 157278753926749490 34588971776418278 97463612004049441))) (.seq (.w4 254245148232458674 76913542053040886 151087399652100142 93660895424349194) (.seq (.w4 125050504932295638 70530071859322 46800053201083698 158126155274454518) (.w4 305374483436999042 195698378991667913 86739542 0)))))))
def a26 : List (Nat × Nat) := [(322,6457135087269743829037),(289,594263207353207915817692667945),(332,475421871936590252615976615981),(636,4868211635879827529779548499845153),(245,39880410010968722308007085706458955821),(2169,39880410010968722344909581053132800045),(661,686051292726652728890664661409934896168976)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 50 then (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x28045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa48508b31165e2c145798ac5157a29fc53a8a63147027544b887f10e361c4835f86920cb8196432905f80b64160829d052008f010e81fb03f2076e0ec01b581c6021002400258014 else (if page < 2 then 0x28845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a021403 else 0x29065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a221443)) else (if page < 4 then 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a429484 else (if page < 5 then 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5490a9195222a425480a8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505))) else (if page < 9 then (if page < 7 then 0x2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af255e0abb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612abe5578aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa41547 else (if page < 8 then 0x2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5856acad515a92b50569cad315a52b48568cad095a02b3e5678ace959c2b365668acc95982b2e5650ac995922b225640ac7958e2b1a5630ac5958a else 0x2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af395e62bca5790af195e22bc25780aef95de2bba5770aed95da2bb25760aeb95d62baa5750ae995d22ba25740ae795ce)) else (if page < 10 then 0x2c9e5938b26964c2c965928b2496482c8e5918b2296442c845904b20163f2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f else (if page < 11 then 0x2d225a40b47968e2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b289650 else 0x2da65b48b6896d02d9e5b38b6696cc2d965b28b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b499692)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x2e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dc2db65b68b6c96d82dae5b58b6a96d4 else (if page < 14 then 0x2eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf4b9e173b2e745ce4b9c17372e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b9716 else 0x2f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac1757)) else (if page < 16 then 0x2fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc9798 else (if page < 17 then 0x303a6070c0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc049808300e6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff25fe0bfb97f62fea5fd0bf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d9 else 0x30be6178c2e985c30b66168c2c985830ae6158c2a985430a46144c28184f309c6134c26184b30946124c241847308c6114c22184330846104c20183f307c60f4c1e183b307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e))) else (if page < 21 then (if page < 19 then 0x3140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc43188431066208c40988030fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c309860 else (if page < 20 then 0x31cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62ccc5898b0315c62b4c5618ab315262a0c5398a6314a628cc5118a1 else 0x324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e7)) else (if page < 23 then (if page < 22 then 0x32ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928 else 0x3350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb49968) else (if page < 24 then 0x33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866bccd719ad335866accd519a9 else 0x345c68b4d161a2b345468a4d141a27344c6894d121a2334426880d0f9a1e343a6870d0d9a1a3432685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0x34de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f else (if page < 27 then 0x355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a70 else 0x35e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0)) else (if page < 29 then 0x36706cdcd9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436446c84d8f9b1e363a6c70d8d9b1a36306c58d8a9b1436266c48d881b0f361c6c34d861b0b36146c24d839b06360a6c10d819b0236026c00d7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af1 else (if page < 30 then 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da41b47368c6d14da21b4336826d00d9f9b3d36786cecd9d1b39 else 0x377e6ef8dde9bbc37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e84dd01b9f373c6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d))) else (if page < 34 then (if page < 32 then 0x380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ea6fccdf91bf137e06fbcdf71bed37d86fa4df41be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b06f5cdeb1bd537a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0 else (if page < 33 then 0x389c7134e261c4b38947124e241c47388c7114e221c4338847104e1f9c3e387a70f0e1d9c3a387070dce1b1c32386270c0e179c2e385a70b0e151c293850709ce131c253848708ce111c213840707ce0f1c1c38367068e0c9c18382e7058e0a9c1438267048e089c10381e7038e061c0b38147024e041c07 else 0x3920723ce469c8c39167228e449c88390e7218e429c8439067208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f)) else (if page < 35 then 0x39a67348e689cd0399e7338e669ccc39967328e649cc8398e7318e629cc439867308e609cc0397e72f8e5e9cbc397472e4e5c1cb7396c72d4e5a1cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c963928724ce491c91 else (if page < 36 then 0x3a267448e889d103a1e7438e869d0c3a167428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a9cf439e673c8e789cf039de73b8e769cec39d673a8e749ce839ce7398e729ce439c67388e709ce039be7378e6e9cdc39b67368e6c9cd839ae7358e6a9cd4 else 0x3aa8754cea91d513aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d14)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0x3b28764cec91d913b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d55 else (if page < 39 then 0x3baa7750ee99dd23ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d95 else 0x3c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd6)) else (if page < 41 then 0x3cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e453c88790cf211e413c8078fcf1f1e3d3c7878ecf1d1e393c7078d8f1a9e343c6678c8f189e303c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e17 else (if page < 42 then 0x3d327a60f4b9e963d2a7a50f499e923d227a40f479e8e3d1a7a30f451e893d107a1cf431e853d087a0cf411e813d0079fcf3f1e7d3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e59 else 0x3db27b60f6b9ed63daa7b50f699ed23da27b40f679ece3d9a7b30f659eca3d927b20f639ec63d8a7b10f619ec23d827b00f5f9ebe3d7a7af0f5d9eba3d727ae0f5b9eb63d6a7ad0f599eb23d627ac0f579eae3d5a7ab0f559eaa3d527aa0f539ea63d4a7a90f519ea23d427a80f4f9e9e3d3a7a70f4d9e9a))) else (if page < 46 then (if page < 44 then 0x3e3a7c6cf8c9f183e2e7c58f8a9f143e267c48f889f103e1e7c38f869f0c3e167c28f849f083e0e7c18f829f043e067c08f809f003dfe7bf8f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc27b80f6f9ede3dba7b70f6d9eda else (if page < 45 then 0x3ec67d84fb01f5f3ebc7d74fae1f5a3eb27d60fab9f553ea87d4cfa91f513ea07d3cfa71f4d3e987d2cfa51f483e8e7d18fa29f443e867d08fa09f403e7e7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f999f323e627cc0f979f2e3e5a7cb0f959f2a3e527ca0f939f263e4a7c90f919f223e427c80f8f9f1e else 0x3f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f65)) else (if page < 48 then (if page < 47 then 0x3fca7f90ff19fe23fc27f80fef9fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd31fa5 else 0x405680a9014a028404e8099012a0234042808100fa01e403a807100da01a4032806100ba016402a8051009a01240228041007a00e401a803100520094010801d002a004400680090009fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe27fc0ff79fee3fda7fb0ff59fea3fd27fa0ff39fe6) else (if page < 49 then 0x40ea81d1039207140e081bd037206c40d681a9034a06840cc8195032206340c48185030205e40ba817102da05a40b2816102ba05640aa8151029a05240a28141026a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407080dd01b2035406880cd018a030405e80b9016a02c else 0x417282e105ba0b6416a82d1059a0b1415e82b9056a0ac415682a9054a0a8414e8299052a0a441468289050a0a0413e827904ea09c4136826904ca098412e825904aa09441268249048208f411c8235045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba076)))))) else (if page < 75 then (if page < 62 then (if page < 56 then (if page < 53 then (if page < 51 then 0x41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e241c2838106fa0de41ba837106da0da41b2836106ba0d641aa8351069a0d241a28341067a0ce419a8331065a0ca41928321063a0c6418a8311061a0c24182830105fa0be417a82f105da0ba else (if page < 52 then 0x427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d0912121423e847908ea11c4236846908ca118422e845908aa11342248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb else 0x42fa85f10bda17a42f285e10bba17642ea85d10b9a17242e285bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141428084fd09f213d)) else (if page < 54 then 0x437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198432e86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e else (if page < 55 then 0x440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c4438687090e0a1c0 else 0x44848905120223f447c88f511e223b447288e111ba235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201))) else (if page < 59 then (if page < 57 then 0x45048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f44dc89b5136226b44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c89151222243 else (if page < 58 then 0x458c8b1516222c345848b0515fa2be457a8af115da2ba45728ae115ba2b6456a8ad1159a2b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a35146228b45148a251442287450c8a151422283 else 0x46108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ec45d68ba9174a2e845ce8b99172a2e445c68b8517022df45bc8b7516e22db45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7)) else (if page < 60 then 0x46968d291a4a348468e8d191a2a34446868d091a0a340467e8cf919ea33c46768ce919ca337466c8cd519a233346648cc5198232f465c8cb5196232b46548ca51942327464c8c95191a32246428c8118fa31d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d1852309 else (if page < 61 then 0x47168e291c4a388470e8e191c2a38447068e091c0a38046fe8df91bea37c46f68de91bca37846ee8dd91baa37446e68dc91b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36446c68d891b0a36046be8d791aea35c46b68d691aca35846ae8d591aaa35446a68d491a8a350469e8d391a6a34c else 0x479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e811cfa39e473a8e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d)))) else (if page < 68 then (if page < 65 then (if page < 63 then 0x4820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947ee8fd91faa3f447e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf else (if page < 64 then 0x48a49145228244f489a9131225a44a48929121223a446488a9111221a4424882910121fa43e487a90f121da43a487290e121ba436486a90d1219a432486290c1217a42e485a90b1215a42a485290a1213a426484a9091211a4224842908120fa41e483a907120da41a4832906120ba4154828904d2092411 else 0x492a9251249a49249229241247a48e491a923124524894910921d24324854908920d2412481490091fd23f247c48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a2453)) else (if page < 66 then 0x49b0935d26b24d549a8934d26924d149a0933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824ae495a92b1255a4aa495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932926124ba496 else (if page < 67 then 0x4a36946928ca5174a2c945528a25134a249441287a50e4a1a9431285a50a4a129421283a5064a0a9411281a5024a02940127fa4fe49fa93f127da4fa49f293e127ba4f649ea93d1279a4f249e293c1277a4ee49da93b1275a4ea49d293a1273a4e649ca938d27124e149c0937d26f24dd49b8936d26d24d9 else 0x4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694c9298a5304a5e94b9296a52c4a5694a9294a5284a4e9499292a5244a469489290a5204a3e947928ea51c))) else (if page < 71 then (if page < 69 then 0x4b3a96712cda59a4b3296612cba5964b2a96512c9a5924b2296412c7a58e4b1a96312c5a58a4b1296212c3a5864b0a96112c1a5824b0296012bfa57e4afa95f12bda57a4af295e12bba5764aea95d12b9a5724ae295c12b7256d4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c else (if page < 70 then 0x4bba97712eda5da4bb297612eba5d64baa97512e9a5d24ba297412e7a5ce4b9a97312e5a5ca4b9297212e3a5c64b8a97112e1a5c24b8297012dfa5be4b7a96f12dda5ba4b7296e12dba5b64b6a96d12d9a5b24b6296c12d7a5ae4b5a96b12d5a5aa4b5296a12d3a5a64b4a96912d1a5a24b4296812cfa59e else 0x4c3a987130da61a4c32986130ba6164c2a9851309a6124c229841307a60e4c1a9831305a60a4c129821303a6064c0a9811301a6024c0298012ffa5fe4bfa97f12fda5fa4bf297e12fba5f64bea97d12f9a5f24be297c12f7a5ee4bda97b12f5a5ea4bd297a12f3a5e64bca97912f1a5e24bc297812efa5de)) else (if page < 73 then (if page < 72 then 0x4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c929921323a6464c8a9911321a6424c82990131fa63e4c7a98f131da63a4c7298e131ba6364c6a98d1319a6324c6298c1317a62e4c5a98b1315a62a4c5298a1313a6264c4a9891311a6224c42988130fa61e else 0x4d3e9a7934ea69c4d369a6934ca6984d2e9a5934aa6944d269a49348a6904d1e9a39346a68c4d169a29344a6884d0e9a19342a6844d069a09340a6804cfe99f933ea67c4cf499e533c26774cec99d533a26734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f) else (if page < 74 then 0x4dc09b7d36f26dd4db69b6936ca6d84dae9b5936aa6d44da69b49368a6d04d9e9b39366a6cc4d969b29364a6c84d8e9b19362a6c44d869b09360a6c04d7e9af935ea6bc4d769ae935ca6b84d6e9ad935aa6b44d669ac9358a6b04d5e9ab9356a6ac4d569aa9354a6a84d4e9a99352a6a44d469a89350a6a0 else 0x4e469c89390a7204e3c9c7538e271b4e349c6538c27174e2c9c5538a27134e249c45388270f4e1c9c35386270b4e129c21383a7064e0a9c11381a7024e029c0137fa6fe4dfa9bf137da6fa4df29be137ba6f64dea9bd1379a6f24de29bc1377a6ed4dd89bad37526e94dd09b9d37326e54dc89b8d37126e1))))) else (if page < 88 then (if page < 81 then (if page < 78 then (if page < 76 then 0x4ec89d8d3b127614ec09d7d3af275d4eb89d6d3ad27594eb09d5d3ab27554ea89d4d3a927514ea09d3d3a7274d4e989d2d3a527494e909d1d3a327454e889d0d3a127414e809cfd39f273d4e789ced39d27394e709cdd39b27354e689ccd39927314e609cbd397272d4e589cad39527294e509c9d3932724 else (if page < 77 then 0x4f489e8d3d127a14f409e7d3cf279d4f389e6d3cd27994f309e5d3cb27954f289e4d3c927914f209e3d3c7278d4f189e2d3c527894f109e1d3c327854f089e0d3c127814f009dfd3bf277d4ef89ded3bd27794ef09ddd3bb27754ee89dcd3b927714ee09dbd3b7276d4ed89dad3b527694ed09d9d3b32765 else 0x4fca9f913f1a7e24fc29f813efa7de4fba9f713eda7da4fb29f613eba7d64faa9f513e9a7d24fa29f413e7a7ce4f9a9f313e5a7ca4f929f213e3a7c64f8a9f113e1a7c24f829f013dfa7be4f7a9ef13dda7ba4f729ee13dba7b64f6a9ed13d9a7b24f629ec13d7a7ae4f5a9eb13d5a7aa4f529ea13d3a7a5)) else (if page < 79 then 0x504ca09541228235044a085410281f503ca07540e281b5034a06540c2817502ca05540a28135024a045408280f501ca035406280b5012a021403a806500aa011401a8025002a0013ffa7fe4ffa9ff13fda7fa4ff29fe13fba7f64fea9fd13f9a7f24fe29fc13f7a7ee4fda9fb13f5a7ea4fd29fa13f3a7e6 else (if page < 80 then 0x50d0a19d433286550c8a18d431286150c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d2839506ea0d541a28335064a0c5418282f505ca0b5416282b5054a0a54142827 else 0x5150a29d45328a55148a28d45128a15140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad4352869))) else (if page < 84 then (if page < 82 then 0x51d0a39d47328e551c8a38d47128e151c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a9 else (if page < 83 then 0x5256a4a9494a928524ea499492a9245246a489490a920523ea47948ea91c5234a46548c2917522ca45548a29135224a445488290f521ca435486290b5214a4254842907520ca411481a9025202a40147fa8fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e9 else 0x52daa5b14b5a96a52d2a5a14b3a96652caa5914b1a96252c2a5814afa95e52baa5714ada95a52b2a5614aba95652aaa5514a9a95252a2a5414a7a94e529aa5314a5a9495290a51d4a329455288a50d4a129415280a4fd49f293d5278a4ed49d29395270a4dd49b29355268a4cd498a930525ea4b9496a92c)) else (if page < 86 then (if page < 85 then 0x5368a6cd4d929b15360a6bd4d729ad5358a6ad4d4a9a8534ea6954d229a35342a6814cf299d5338a66d4cd29995330a65d4cb29955328a64d4c929915320a6394c6298b5314a6254c42987530ca6154c229835304a6014bfa97e52faa5f14bda97a52f2a5e14bba97652eaa5d14b9a97252e2a5c14b7a96e else 0x53f2a7e14fba9f653eaa7d14f9a9f253e2a7c14f7a9ed53d8a7ad4f529e953d0a79d4f329e553c8a78d4f0a9e053bea7794eea9dc53b6a7694eca9d853aaa7514e929d153a0a73d4e729cd5398a72d4e529c95390a71d4e329c55388a70d4e129c15380a6fd4df29bd5378a6ed4dd29b95370a6dd4db29b5) else (if page < 87 then 0x5478a8ed51d2a395470a8dd51b2a355468a8cd5192a315460a8bd5172a2d5458a8ad5152a29544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a80950029ff53faa7f14fda9fa else 0x54faa9f153daa7a54f2a9e153baa7654eaa9d1539aa7254e2a9c1537aa6e54d8a9ad5352a6954d0a99d5332a6554c8a98d5312a6154c0a97d52f2a5d54b8a96d52d2a5954b0a95d52b2a5554a8a94d5292a5154a0a93d5272a4d5498a92d5252a495490a91d5232a455488a90d5212a415480a8fd51f2a3d)))) else (if page < 94 then (if page < 91 then (if page < 89 then 0x557caaf555e2abb5574aae555c2ab7556caad555a2ab35564aac55582aaf555caab55562aab5554aaa55542aa7554caa955522aa35544aa855502a9f553caa7554e2a9b5534aa6554c2a97552caa5554a2a935524aa455482a8e551aaa31545aa8a5512aa21543aa86550aaa11541aa825502aa0153faa7e else (if page < 90 then 0x560aac115812b015600abfd57f2afd55f8abed57d2af955f0abdd57b2af555e8abcd5792af155deabb9576aaec55d6aba55742ae755ccab955722ae355c2ab7d56f2add55b6ab6956c2ad755acab5556a2ad355a4ab455682acf559cab355662acb5594ab255642ac7558cab155622ac35584ab055602abf else 0x56a0ad3d5a72b4d5698ad2d5a52b495690ad1d5a32b455688ad0d5a0ab40567eacf959eab3c5676ace559c2b37566cacd5599ab315660acbd5972b2d5658aca9594ab28564eac99592ab245646ac89590ab20563eac7958e2b1b5634ac6558bab16562aac51589ab125620ac35585ab0a5612ac21583ab06)) else (if page < 92 then 0x5724ae455c82b8f571cae355c62b8b5714ae255c42b87570cae155c22b835704ae055c02b7f56fcadf55be2b7b56f4ade55bc2b7756ecadd55ba2b7356e4adc55b82b6f56dcadb55b62b6a56d2ada15b32b6556c8ad8d5b12b6156c0ad7d5af2b5d56b8ad6d5ad2b5956b0ad5d5ab2b5556a8ad4d5a92b51 else (if page < 93 then 0x57a6af495e8abd0579eaf395e6abcc5796af295e4abc8578eaf195e2abc45786af095e0abc0577eaef95deabbc5776aee95dcabb8576eaed95daabb45766aec95d8abb0575eaeb95d6abac5754aea55d42ba7574cae955d22ba35744ae855d02b9f573cae755ce2b9b5734ae655cc2b97572cae555ca2b93 else 0x5834b06160b2c155828b04d608ac10581eb039606ac0c5814b0256042c07580cb0156022c035804b0056002bff57fcaff55fdabfa57f2afe15fbabf657eaafcd5f92bf157e0afbd5f72bed57d8afad5f52be957d0af9d5f32be557c6af895f0abe057beaf795eeabdc57b6af695ecabd857aeaf595eaabd4))) else (if page < 97 then (if page < 95 then 0x58c4b18562fac5e58bab17162dac5a58b2b16162bac5658aab14d6292c5158a0b13d6272c4d5898b12d624ac48588eb119622ac435884b1056202c3f587cb0f561e2c3b5874b0e561c2c36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a1613ac265848b08d6112c215840b07960eac1c else (if page < 96 then 0x594cb291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac925922b241647ac8d5918b22d6452c895910b21d6432c855908b20d6412c815900b1fd63eac7c58f6b1e963cac7858eeb1d963aac7458e6b1c9638ac7058deb1b9636ac6c58d6b1a9634ac6858ceb199632ac64 else 0x59d4b3a56742ce659cab391671ace259c2b38166facde59bab37166dacd959b0b35d66b2cd559a8b34d6692cd159a0b33d6672ccd5998b32d6652cc95990b31d6632cc55988b30d6612cc15980b2fd65f2cbd5978b2ed65d2cb95970b2dd65b2cb55968b2cd6592cb15960b2bd6572cac5954b2a56542ca7)) else (if page < 99 then (if page < 98 then 0x5a5cb4b56962d2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a3ab47168dad1a5a32b46168bad165a2ab4516892d115a20b43d6872d0d5a18b42d6852d095a0eb419682ad045a06b409680ad0059feb3f967eacfc59f6b3e967cacf859eeb3d967aacf459e4b3c56782cef59dcb3b56762ceb else 0x5ae4b5c56b82d6f5adcb5b56b62d6b5ad4b5a56b42d675accb5956b22d635ac4b5856b02d5f5abcb5756ae2d5b5ab4b5656ac2d575aacb5556aa2d535aa4b5456a82d4f5a9cb5356a62d4b5a94b5256a42d475a8cb5156a22d435a84b50569fad3e5a7ab4ed69d2d395a70b4dd69aad345a66b4c56982d2f) else (if page < 100 then 0x675ad795a4bb58b6db6d675b42341e6c5ec5cd75eb7096e0cd2f59a537076216d5299242f796246d5f5aebb5af5de2db25a47b6906e4eb7896ea2dd35ba0b7356e52dc55b7eb6f96deadb95b5ab6b16d3ada45b46b6816ce2d9a5b26b6396c6ad8a5b12b5f56be2d7b5af4b5e56bc2d775aecb5d56ba2d73 else 0x61c6db1d7a1b0ca5f34bdbd7c82f59617cba59ae136bc6764d5717a2312f6136c4f583fb0015e7ad06978832776c7cbed1769b2c762a8cf65976ae5f5fecbfb181335a76b6ed6c99e4af28)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<11854 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-11854)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 40, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<6440) : wantedMask i=outRhs i := by
  by_cases he0_50 : i<3200
  · by_cases he0_25 : i<1600
    · by_cases he0_12 : i<768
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
          · by_cases he9_10 : i<640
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
      · by_cases he12_18 : i<1152
        · by_cases he12_15 : i<960
          · by_cases he12_13 : i<832
            · have h := outPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · by_cases he13_14 : i<896
              · have h := outPg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := outPg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := outPg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := outPg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
        · by_cases he18_21 : i<1344
          · by_cases he18_19 : i<1216
            · have h := outPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · by_cases he19_20 : i<1280
              · have h := outPg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
          · by_cases he21_23 : i<1472
            · by_cases he21_22 : i<1408
              · have h := outPg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
              · have h := outPg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
            · by_cases he23_24 : i<1536
              · have h := outPg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
              · have h := outPg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
    · by_cases he25_37 : i<2368
      · by_cases he25_31 : i<1984
        · by_cases he25_28 : i<1792
          · by_cases he25_26 : i<1664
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
          · by_cases he28_29 : i<1856
            · have h := outPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · by_cases he29_30 : i<1920
              · have h := outPg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
              · have h := outPg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
        · by_cases he31_34 : i<2176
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
          · by_cases he34_35 : i<2240
            · have h := outPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · by_cases he35_36 : i<2304
              · have h := outPg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
      · by_cases he37_43 : i<2752
        · by_cases he37_40 : i<2560
          · by_cases he37_38 : i<2432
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
        · by_cases he43_46 : i<2944
          · by_cases he43_44 : i<2816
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
          · by_cases he46_48 : i<3072
            · by_cases he46_47 : i<3008
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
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
  · by_cases he50_75 : i<4800
    · by_cases he50_62 : i<3968
      · by_cases he50_56 : i<3584
        · by_cases he50_53 : i<3392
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
          · by_cases he53_54 : i<3456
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
        · by_cases he56_59 : i<3776
          · by_cases he56_57 : i<3648
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
            · by_cases he57_58 : i<3712
              · have h := outPg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
              · have h := outPg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
          · by_cases he59_60 : i<3840
            · have h := outPg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
            · by_cases he60_61 : i<3904
              · have h := outPg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
              · have h := outPg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
      · by_cases he62_68 : i<4352
        · by_cases he62_65 : i<4160
          · by_cases he62_63 : i<4032
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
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
        · by_cases he68_71 : i<4544
          · by_cases he68_69 : i<4416
            · have h := outPg68 ⟨i-4352,by omega⟩
              rw [show 4352+(i-4352)=i by omega] at h
              exact h
            · by_cases he69_70 : i<4480
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := outPg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := outPg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := outPg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
    · by_cases he75_88 : i<5632
      · by_cases he75_81 : i<5184
        · by_cases he75_78 : i<4992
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
          · by_cases he78_79 : i<5056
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
          · by_cases he84_86 : i<5504
            · by_cases he84_85 : i<5440
              · have h := outPg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := outPg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
            · by_cases he86_87 : i<5568
              · have h := outPg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
      · by_cases he88_94 : i<6016
        · by_cases he88_91 : i<5824
          · by_cases he88_89 : i<5696
            · have h := outPg88 ⟨i-5632,by omega⟩
              rw [show 5632+(i-5632)=i by omega] at h
              exact h
            · by_cases he89_90 : i<5760
              · have h := outPg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
              · have h := outPg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
          · by_cases he91_92 : i<5888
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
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
