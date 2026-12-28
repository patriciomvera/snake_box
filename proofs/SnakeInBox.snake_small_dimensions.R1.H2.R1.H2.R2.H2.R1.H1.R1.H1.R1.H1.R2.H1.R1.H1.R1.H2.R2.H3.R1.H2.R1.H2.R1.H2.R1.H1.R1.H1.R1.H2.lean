import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x4ec13a04e013604d413304c813104c012f04b812d04b012a049c12604901230434109042010304040f303ac0dc036c0da03600d703580d503500cf03380a70284093024008a022408101fc07b01bc06c01ac060017405b0168059015004d010803f00ec024006c01a00640180058014 else 0x99c26609902630988261097825d093823f08f423908e023508cc2300870218085c216084420c082c2080810203080820108001f907e01f707d81f507d01ef07b41ec07a81e807941e407801d707441a806901a306681990660197064018e063418b061418305b8164057814d04fc13c) else (if page < 3 then 0xc503130c183050c103030c083010c002fc0bec2fa0be42e40b842df0b642d80b5c2d60b502d30b442d00b3c2cd0b302cb0b202c70b182c50b102be0adc2b50ac82af0ab82ac0aa42a80a982a50a8c2a20a7c29e0a742970a582950a502930a1827809c427009bc26e09b426a09a4268 else (if page < 4 then 0x11f047b11e047411b4465118044f113044a1120442110443210bc42c10ac416103040b102840910203fb0fe83f90fe03f70fd83f30fc83e60f743d60f4c3ce0f2c3c80f043c00efc3b80ed43b20ec43ac0eac3aa0e643940e283890e203870e183780dd436e0d0033f0cf833d0c9c324 else 0x14f853d14f053b14e853914e053714a8528148c521148051f147851d146c51a1464518145c51514505131448511143850d143050b142850914144fd13b44ea13a44e813984e4138c4e2135c4d5132c4c913084c113004bd12ec4ba12e44b812d44b412cc4b212a04941238488121c483))) else (if page < 8 then (if page < 6 then 0x17fc5fe17f45fc17ec5fa17dc5f517c85e917785d517445ce17205c717145c4170c5c216fc5bb16d85b516d05b316c85b116b45aa16a45a8169c59d1660595164058f16385851610583160458015f857d15e056d15b056a159c565158c560157855d154054e153454a1518541150053f else (if page < 7 then 0x1adc6b61ac86b11ab06ab1a9c6a41a8c6a21a686991a606961a546941a486891a206851a106831a0067c19dc67519d067319b866d19a8668199c6661994664198c6621984660197c65d19686531948651192863f18cc63218c463018bc62e189c6251868617185060e183460b1804600 else 0x1d9c7651d8475f1d647561d507501d3c74e1d3074b1d287441d0c7421d047401cfc73e1ce07341cb07261c947241c8c7221c687191c607171c587131c487111c3070b1c287091c1c7001bf46f21bc46f01bbc6ee1bb46e91b9c6e61b946e41b8c6e11b606d31b306bc1aec6ba1ae46b8)) else (if page < 9 then 0x2098824208c81f204080e203480a20208072018805200c8011ff47fb1fe47f81fdc7f61fd07f21fc47f01fb87ed1fac7ea1f987e41f707d91f5c7d61f4c7d11f407cd1f287c81f187c51f107c31ef87bd1eec7ba1ed079e1e587951e4078e1e207841e0c7821e0477e1df47761dc076e else (if page < 10 then 0x247491a246491823e88f823b88ec23ac8e823948e423888db235c8d623548d4234c8cf23388cc232c8be22f08bb22e88b622b08ab22a88a922a0898224888f223088b22288892220883220888121d487421cc87221c487021bc858215c854214484f2120846211483420ac82920a0827 else 0x27789dd27709db27649d8275c9d527509d026e49b826d89b026b89ad26b09aa26a49a5267899c266c99a2660995264c98125f097b25e897625d497325c897125c096f25b896d25b096b25a8966257495c256c9592560956254c952254094f253894d24f893d24bc92e24b492c24ac92a)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2968a592960a532944a4e2930a4b2920a472918a452910a432908a412900a3f28f8a3d28eca3928e0a3728d8a3528c8a3128c0a2f28b8a2c28a4a242884a1e2874a1c286ca172858a152850a122844a10283ca0e2834a0c2824a0728189fa27cc9ee27b49eb27909e327889e127809df else (if page < 13 then 0x3290b292c94b242c8cb222c84b1d2c6cb1a2c50b132c3cb0e2bf8afd2bc4ac42b0cabb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a812a00a7f29f8a7d29eca7a29e4a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b else 0x3d88f613d70f5b3d5cf523c2cf013c00efc3becefa3be4ef83bd0ef23bc4eed3bb0ee73b68dd53750dd03714dc136f0db735b4d6c35acd68359cd653590d633580d5d3560d57354cd523538d4d351cd433508d393450cfe33f4cf933e0cf733d4cf133bccee33a8ce93390cda3364cac)) else (if page < 15 then 0x40fd03d40f103b40e103740d9021408101f407101b4069019406101740510123ff8ffd3fe4ff83fdcff63fd4ff43fc4fef3fb8fea3fa4fd73f4cfd23f44fd03f3cfc93f20fc43f0cfbe3eacfa73e98fa53e8cf9d3e70f973e58f903de0f773dd8f733dc8f713dc0f6f3db8f6b3da4f68 else (if page < 16 then 0x470d1c246d51b346951a3465d196462518845f117b45e517545b116b457d15c456114e453514944c512f4491123445d116442910843f90fd43c90f0439d0e443890cd430d0bb42e10b142ad0a8428507341c506a41a50654191063418105f417905d4169058413d04e4135044410d042 else 0x4ded36f4d893554d5134e4d193444ce53364cc132a4c8931e4c513064be52f84bbd2e84b9d2e54b752d74b512cb4b112c34ae52b44ac92a74a8d2a24a5d2954a1d28549d9274499926449612534945246490924148e523848892204865210483920847f11fa47b11eb47751db473d1ce))) else (if page < 20 then (if page < 18 then 0x50d543450cd43150c142f50b942d50b142b50a942950a1427509942550914235089421508141f507541950614175055414504d4125045410503d405501140350054004ff93fd4ff13fb4fe93f94fe13f74fd93f54fc53ef4fb53eb4fa93e94f9d3e54ee93b64ec53ab4e9139d4e5d391 else (if page < 19 then 0x524d4925245490523d48e523548c522d48a5225488521d48652154845209481520147f51d147351c947151c146f51b946d51a5468519d464518d461518145d51714585159454514d4525145450513944d513144b5125448511d4465115444510d442510544050fd43d50f143b50e9436 else 0x54c553054bd52c54a1521547951a5465518545d51554515135449510543d50d542d509541950353f14fa53e54f753c14ed53ad4e9539d4e5538d4e253854df53694d553414cd532d4c553014b752d94b552d14ae52b54ac52ad4a952994a1527d49e527549b526949952614975255494)) else (if page < 21 then 0x57315ca57195c357095c156f15bb56e55b856cd5ac56ad5aa56a15a6568d5a0567d59c566d599565d591564158f563558b56295895621587560957e55f157955e157655d157355c956f55a956955a15675589561558155d557155755595555549550553d54c55215475519543550153f else (if page < 22 then 0x5965657594964e593164b5929649592163d58ed63a58dd63458c162f58b962d58b1629589d625588d621587561a58516135849610583d60e583560b58296055811602580560057fd5fd57e95f657c55f057bd5ee57ad5e657955e4578d5e257855df57755dc576d5d957555d157395cd else 0x5bfd6f85bd96f15bb96e85b9d6e65b956e45b696d95b596d25b416cf5b356cc5b2d6ca5b196c25b056be5aed6b85ad96b05ab96ad5aad6a95aa16a75a996a55a916a25a856a05a716965a556945a4568f5a296895a216875a1967d59e567759d567259c166f59b566c59a5663598565e))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x5ea97a85e9d7a55e8d79f5e7179a5e657935e4178d5e2d7895e217875e0177e5df57785dd976d5da17665d8575f5d717525d4174e5d357475d0973e5cf573b5ce57385cd17315cad72a5ca57285c997245c8971e5c697195c617155c4970f5c3970c5c2d7095c217065c157045c0d702 else (if page < 25 then 0x60c583060b582c60a5825608d81e607581b606981960618176051810603d80d6031809601d805600d7ff5ff97fd5ff17fb5fdd7f55fd17f25fc57f05fad7ea5f997e55f857e05f757dc5f617d65f417cf5f397c75f157c45f057bd5ef17ba5ee57b75ed17b25ec57af5eb97ad5eb17ab else 0x63018be62f18bb62e98b862c98b162b98ad62a58a8629d8a662958a26275896625588f623588c622d8866215883620987f61f987c61ed87a61e587861dd87361c987161bd86e61b586c61ad86a61a18666195861618185f617585c616985861598526125848610983f60f583a60e1836)) else (if page < 27 then 0x65c196e65a9969659996065759556551951653994d652d946650994064f193764d993564d193364c192b64a992964a1925648191e645d916643990163fd8fe63f18fa63e58f863d18e8639d8e2637d8de63718db63658d8635d8d563518d363498d163418cf63318cb63298c963218c1 else (if page < 28 then 0x6861a176859a126845a10683da0e6835a08681da06680da0267f99fc67ed9f367bd9ee679d9e567899de676d9d9675d9d367499cc672d9ca67259c8670d9ba66e19b566c59ae66ad9a966a19a766919a1668199f667999d66719996659991664198d6629989660d98065e597565d1973 else 0x6aa1aa76a91aa26a71a9a6a65a976a59a8b6a21a8769e5a7869dda7669cda7269c1a6f69b5a6c69ada6a6999a636989a616979a5d696da5a6959a55694da4f6939a48691da466911a436905a4068f5a3b68dda3568cda2e68b5a2968a1a266895a216881a1f6879a1d6871a1b6869a19))) else (if page < 32 then (if page < 30 then 0x6d99b656d75b5a6d55b546d4db526d45b4f6d39b4c6d1db436d05b406cfdb3e6cf5b356cd1b326cc5b306cb9b2d6cb1b2b6c9db266c91b236c85b1d6c69b176c49b0b6c09afa6bb9aeb6ba5ae86b9dae56b91adf6b79add6b6dad96b61ad66b4dad16b41ace6b35ac66ad5ab46ac5ab0 else (if page < 31 then 0x6fb9bed6fb1be66f95be46f8dbe26f7dbde6f6dbda6f55bd46f4dbcd6f31bcb6f29bc66efdbbb6ee9bb96ec5bae6eb1bab6e91ba26e85ba06e7db9e6e75b9a6e65b986e5db956e51b936e39b8d6e2db8a6e21b876e19b856dfdb7e6de1b776dd1b726dc1b6f6db5b6c6dadb696da1b67 else 0x732dcc67309cbc72ddcb572c1cac7295ca27285ca0727dc9d7245c89721dc837209c8171f5c7671d5c7271c5c6d71b1c667191c617181c5e7169c577145c44710dc427105c4070fdc3d70edc3a70e5c3770d9c3270c5c25707dc17704dc10703dc0a7025c057001bfe6fe5bf36fc1bef)) else (if page < 33 then 0x7601d7f75f9d7c75ddd7675cdd7275c1d6f75a1d64758dd627585d5f7579d5b7561d577559d55754dd527541d4f7539d4b7511d4274e5d3874ddd3674d5d3474c5d3074b5d2a749dd267495d1d7461d167439d0b7425d08741dd0473f5cf173c1cee73b5ceb73a5ce2736dcd17339ccd else (if page < 34 then 0x7811e0377f9dfb77d5df177a9de8779dde57791de3777ddde7771dda7765dd77759dd37749dd17741dce7731dcb7729dc9771ddc5770ddc17701dbf76f5dba76e1db676d1db176b5dac76a9da976a1da77699da57691da27679d9d766dd927645d8f7639d8d7631d8b7625d877619d85 else 0x7a2de867a15e847a0de7f79f5e7b79e5e7879dde7679cde6b798de627981e5d7961e547949e4e7931e457905e4078fde3e78f5e3c78ede3a78d5e3478c9e3078bde2e78b5e2c78ade297885e20787de1e7875e1c786de1a7865e18785de167855e127845e10783de0e7829e097821e07)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x7c19f017c01eff7bf9efd7bf1efb7be9ef97be1ef47bcdef07bbdeee7bb5eeb7ba5ee77b99ee47b8dee27b85ee07b71edb7b61ed57b51ed27b41ecf7b35ec47b0debf7af5ebc7addeb57ad1eb17ac1eaf7ab9ead7ab1eab7aa9ea57a85ea07a7de987a5de967a51e927a45e907a3de8c else (if page < 37 then 0x7e5df937e45f8b7e29f897e21f827df5f7c7de5f787dddf737dc5f707db9f6b7da9f677d99f657d89f617d81f5e7d75f5b7d69f587d59f557d4df4e7d35f4c7d2df4a7d25f487d11f437d09f2d7cadf267c8df1f7c79f1d7c69f187c5df167c55f147c4df127c45f0f7c39f0d7c31f07 else 0x808e0228086020807e01e807601b806a0198062017804e012804200f803a00d8026008801e00680160038005ff77fd9fed7fb1fea7fa5fe87f9dfe37f89fe07f7dfdc7f5dfd37f3dfcd7f2dfca7f25fc87f1dfc57f0dfbf7ee5fb47ec9fae7eb5faa7e9dfa67e95f9f7e79f9a7e65f98)) else (if page < 39 then 0x8456111843e10d843210b8422105840e0f983ce0eb839e0e683960e483860d6833e0ce82fe0a0827609c826e099825a090823a08181ea07881c606d819605e817605a8166057815a055815204f813a04a8126048811e0458112041810203b80ea03280c603080ba02d80b202b80aa024 else (if page < 40 then 0x87661d587521d287421c987161c387061bb86ea1b986e21b686ce1b286c61ae86b21ab86aa1a9869e1a3867a1958652193864a18a862618085ea17885c616d85a6168859a16585921638586160857e15b856a159856215785561548546150853a13f84fa13d84f21358496122846a117 else 0x8a2e2898a222878a162818a0227b89ea27989ce27289ba26d89b226a89a2267898e262898625f897225b8952252893624b891e2458912243890624088fa23b88be22c889621e887221a8862217885a214884620d883220a8826208881e20087e21f787da1f487ce1ee87b21e787921de))) else (if page < 44 then (if page < 42 then 0x8d463508d3e34c8d2e34a8d263488cfe33a8ce63368cd63348cce3328cc632e8cb63288c9a3258c923238c8a3218c7e3068bee2f78bd22f28bc22ed8ba62e68b722d98b5a2d58b422cc8afa2bc8ae22b78ace2b08aba2ad8aae2aa8aa62a88a9a2a48a862a08a7629c8a6e2908a3a28d else (if page < 43 then 0x90a6428909a421907e41d906e41a903a40b901a4058fee3f78fc23ef8f863dc8f663d38f3e3cc8f2a3c18f023b98ee23b48ec63af8eb63ab8ea63a48e863a08e763988e5a3938e4638f8e2e3898e223878e1a3838dfa3788dca36c8d9a3658d923638d8a35f8d5e3568d563548d4e352 else 0x92f64bb92ea4b892de4b692d64b492ce4b292c64ae92aa4a9929649c926e49992624979256494924a48f923648b921e486921648091fe47e91f647c91ee47991e247791d647491ce47291c646e91a2467918e462918645e914a451913a44d912e44a911e44190fe43c90ea43290c242f)) else (if page < 45 then 0x94f653c94ce53094be52a9496524948651e9452513944a510943e50e942e50a942650894024fe93ee4f993de4f693d64f493ce4f293c64f093b64ec93ae4ea939e4e693924e393824de93764dc936e4d993624d593524d3934a4d193424cf932e4ca93224c693164c293064c092fe4be else (if page < 46 then 0x961e5869616584960e582960658095fe57e95f657c95ee57a95e257695d657495ce57295c657095be56d95b256b95aa56995a2567959a56595925639586560957e55e957655c956e559955e5569556554954e552954254e953654c952e54a951e5469516544950e542950654094fe53e else 0x97b25a99672590))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2948 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 4, refAt (2944+i.val)<9709 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2948) : refAt i<9709 := by
  by_cases he0_23 : i<1472
  · by_cases he0_11 : i<704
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
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
          · have h := inPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · by_cases he6_7 : i<448
            · have h := inPg6 ⟨i-384,by omega⟩
              rw [show 384+(i-384)=i by omega] at h
              exact h
            · have h := inPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
        · by_cases he8_9 : i<576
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
        · by_cases he11_12 : i<768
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
      · by_cases he17_20 : i<1280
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
        · by_cases he20_21 : i<1344
          · have h := inPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · by_cases he21_22 : i<1408
            · have h := inPg21 ⟨i-1344,by omega⟩
              rw [show 1344+(i-1344)=i by omega] at h
              exact h
            · have h := inPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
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
      · by_cases he29_32 : i<2048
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
    · by_cases he35_41 : i<2624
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
        · by_cases he38_39 : i<2496
          · have h := inPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := inPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := inPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
          · have h := inPg41 ⟨i-2624,by omega⟩
            rw [show 2624+(i-2624)=i by omega] at h
            exact h
          · by_cases he42_43 : i<2752
            · have h := inPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
            · have h := inPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
        · by_cases he44_45 : i<2880
          · have h := inPg44 ⟨i-2816,by omega⟩
            rw [show 2816+(i-2816)=i by omega] at h
            exact h
          · by_cases he45_46 : i<2944
            · have h := inPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4655, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2948) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4655, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92399076754664973 414404977261873446 414870719197031370 110131137010803257) (.w4 414411041758588110 92397603899900582 302941135335665074 415011460980216530)) (.seq (.w4 21043675829971033 111960724598489342 311665747468551502 135744999429573858) (.w4 83399114846580238 85782121271723262 406248005159298150 107880200564314846))) (.seq (.seq (.w4 114070249173230230 92406807695789190 386406562184637874 330809932576370191) (.w4 44124125400732370 91551091313682658 63687155989678626 386256856513972846)) (.seq (.w4 398361512356195274 407235014435605730 302937699239667406 23857519137459230) (.w4 6122190636789018 111823783551107362 44123738838338694 93954932985899234)))) (.seq (.seq (.seq (.w4 386266597509115394 114502262708021339 330814562624540022 399064629460410786) (.w4 44124125400730086 91551091313682658 63687155989678626 92406807713221230)) (.seq (.w4 403611969236577714 120967412674276881 44968292895239374 414835925399709026) (.w4 302939387243596398 82406715180520146 386257518245522946 302938099017494031))) (.seq (.seq (.w4 133043586314087706 386259210387398262 98738069731912650 363458616105700262) (.w4 109151167462189502 111828495288053018 313636986020539106 120543116926059094)) (.seq (.w4 274370587741457782 406248005432190138 363457134298600146 90425200014985898) (.seq (.w4 329401007244125294 386266683705732622 105209601747954634 373026617865216334) (.w4 13303478718892074 370218435327888442 58055977131642082 111255314763161702)))))) (.seq (.seq (.seq (.seq (.w4 414411041474810334 169527549753765298 135567291909876450 118300607135943386) (.w4 124063474082588346 102956845067207782 200488805047012182 290555124030047566)) (.seq (.w4 8937472900271330 135744780057906878 87892195945286054 61161530630409582) (.w4 62560452916087518 84234318143620374 55805513032993090 44685499101022466))) (.seq (.seq (.w4 89159958473542166 414833799603883114 170086428247657590 411599431303107042) (.w4 394428599031890598 156017382388051471 109425224807426014 223144401191111746)) (.seq (.w4 410466685424961326 113789676075421518 336720868582817794 171775333704867258) (.w4 354033628238515202 109001440286027270 161079245992305058 82406973010283514)))) (.seq (.seq (.seq (.w4 414836144372649038 92406807695789190 65515922948826258 44686697371731242) (.w4 411591696295594374 394428599013413598 120542073626865159 334051563608542390)) (.seq (.w4 361627821789357410 170084585706687606 82406973010285026 63696110926105678) (.w4 44975679986544130 44687208499710346 411591696295594374 363501540242166494))) (.seq (.seq (.w4 259035295319793433 380069556641006406 291118911478104070 40468455357744266) (.w4 311948094105255938 135751501658924386 82405091674493666 92396104683031630)) (.seq (.w4 83389583969952914 327850596947921694 30897065250329054 406243933707898646) (.seq (.w4 414657346295376842 76781811390024762 363458255492549066 85780862882360838) (.w4 302947496361134658 414411041522258654 406239488292498866 386406811285138958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 302938386718699015 330807616679947546 375989715929861910 169527549648896130) (.w4 414836144372657586 414411037078126818 386266073823120490 30902897677607579)) (.seq (.w4 200809609035719074 121390148964131385 408358126884820554 302937712122342922) (.w4 411596291983608862 70478267355858 311381716615896206 386406562203241606))) (.seq (.seq (.w4 120545045644878159 37936752837858670 109151167249714550 39759158809537818) (.w4 411589359767584770 307981126153349858 375282403354676306 116182346463124762)) (.seq (.w4 84382219965508878 169530702248747426 39759158710971826 111819377154129922) (.w4 406075155537013474 116041750752068942 112810608401263822 414414095252005282)))) (.seq (.seq (.seq (.w4 111828594292753062 34985396293578246 339674079335754170 112240975277925562) (.w4 411596291983614370 375992516346319570 10919802264816746 386406562184635034)) (.seq (.w4 411167972023774243 354875493282676838 34976098468954114 135886187531807750) (.w4 375989711356505122 109995592171323630 414404049323500182 111828594292753062))) (.seq (.seq (.w4 90425199998086662 161079246266508398 386406562184637874 397557272180728475) (.w4 180222099969350885 10908223023161370 39763866306023814 290411809394852750)) (.seq (.w4 121248762893370422 405263693356141946 302940869007575390 169530951545326646) (.seq (.w4 111828594292753062 90425199981440518 161079246266508398 386266073727315378) (.w4 314767391379794662 51167815965675342 307168474051972106 39761787231346746)))))) (.seq (.seq (.seq (.seq (.w4 171629369274082838 37931405524538110 82411306468582682 55805826506624078) (.w4 44687208499710382 170093570801732106 53563175032918498 414554918772084078)) (.seq (.w4 414835878189007726 394429208696791458 381583379402009314 290415284374146082) (.w4 397516727510566386 90425199972393626 414545684677993582 406248005159300622))) (.seq (.seq (.w4 411591700443632338 210591127808847362 277753608902218502 46523792349137914) (.w4 44686852017423886 169945428789496198 43139563210255074 194713676337712358)) (.seq (.w4 302940018715076402 114209199955190422 44687083955498510 85499370724198790) (.seq (.w4 398219422789863710 160943323140654334 92399076754658014 414404916825760914) (.w4 112250544488132018 116005382323907298 82132988536237322 44977780221873178))))) (.seq (.seq (.seq (.w4 327849922682489226 109151167241200786 160938491380706586 411599431303107042) (.w4 386257518248528974 116050495613208863 211891011210642650 79315597070765146)) (.seq (.w4 97463204003775726 91551950271613150 345721642334225638 336725678757063698) (.w4 399064182865470854 112803040475548270 169523490998657442 82405156099003106))) (.seq (.seq (.w4 23858386946305538 114080393834474778 386256542987652202 93525045546747103) (.w4 311525258966017462 96055768984523474 328132213658553234 386266073587061474)) (.seq (.w4 376828234142821094 84514951303469686 30341364926459290 50457140543038102) (.seq (.w4 170091268477879542 132786075915325922 414827232334125782 411590141315318438) (.w4 406242091270743758 118334288328330346 0 0))))))))
def a0 : List (Nat × Nat) := [(2671,344186021159686301630048198685),(443,13473718800393218046262646545992317267619050910255928260279776168489902108),(2582,5152328792320554398910957748609052),(2216,2832537684720507396336470712747246974325473339),(2201,23097932889660990797298011968394215453),(1426,189218266232102836611465314045085413015580),(2131,345765935062825390708279876493411585589265),(2947,62566634035996419250675759),(628,5111721883151915841581856704397451),(583,631415314130169440494143627311),(311,631420452064902802668136128559),(1717,23386869870378345418731163035807046937952025182270),(840,2843626799846674048596743638830080828580921373)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 386406561975176481 135744320765463843 302948110359792930 44687251475862226) (.w4 161079246196247050 114210977954601686 414404916771237390 406242091268115510)) (.seq (.w4 62429193372281570 120966553498360754 90988652610129186 87188439594370802) (.w4 44123691608507954 90426587279459574 302939949839098990 161079246048529438))) (.seq (.seq (.w4 110843418713468338 414827232671629990 156017382388042015 59746403246483422) (.w4 167412355802401858 410470168420358342 73841318891342 267755857078460590)) (.seq (.w4 108162001968235854 4582444860117862 302940869022777582 311525722716965918) (.w4 23858386639721170 63687155973565722 65523353286422018 83388626235753770)))) (.seq (.seq (.seq (.w4 160943323140523254 386265828782190002 42018762547175599 135884735875588570) (.w4 294363548760878582 92396778929457990 169949762412946534 411591700435112658)) (.seq (.w4 82132983977815554 294211896848394978 107876210769330786 406238899731893274) (.w4 353615005403687882 407935059682593794 84374969811537606 169527811916246518))) (.seq (.seq (.w4 349524058550239910 92396104956316702 294221222022676706 111823783551107246) (.w4 82414458953212078 386266073822997938 84519610554100454 135886097688628450)) (.seq (.w4 112811888330213822 411589299556393378 349524058830212270 111828332023066114) (.seq (.w4 353650160870432942 157697423244463949 136022785022829346 302937510636363194) (.w4 406238899731890854 156288983162722447 380910219449798954 95351540353928274)))))) (.seq (.seq (.seq (.seq (.w4 68751721424953442 339673344998059458 302950077417458014 169530951545326622) (.w4 82132983977804454 4574224196242538 65516051797060890 90425200009872794)) (.seq (.w4 161079246219977838 386406562184637874 80026239801487 113798708669387138) (.w4 30902601183595746 135886097385984842 221171795789416894 90425200014985538))) (.seq (.seq (.w4 8384547437749358 170093652202168738 82406973010285026 414827232676621826) (.w4 394425794144045342 200033947863952098 44123743415505442 311525357583926510)) (.seq (.w4 93241405758182098 83293200926714826 414686554973211881 83251866130517050) (.w4 302950077409725018 23860177950286486 82132983977815322 411589604670513326)))) (.seq (.seq (.seq (.w4 309381826650254050 337982712561472274 99021465406868282 63686533298988218) (.w4 414411041530651042 82132984029326770 386266073766371502 41591627021789926)) (.seq (.w4 302950077708569978 381332362211857106 120965166213172926 414263629812928278) (.w4 294363248172672110 302950103207315742 411591700443632338 414870719204503042))) (.seq (.seq (.w4 219025223607457129 394416998048404570 206113442649512019 21886657393527866) (.w4 386255980467915858 13583672940145382 353647106912879250 382316932633140557)) (.seq (.w4 111961660691916610 280844224442341250 75368109793282362 44122252731024622) (.seq (.w4 246360997073585406 91278537250635778 274375582891319954 111818655731747594) (.w4 112240722166352190 107880200572838306 109003699592438422 93945093182521582))))))) (.seq (.seq (.seq (.seq (.seq (.w4 394428603053580854 280850640060656354 65239301275320690 75364927391203350) (.w4 311250458221020390 108167997624884366 337137574729821262 341082841439996690)) (.seq (.w4 302943905585499922 311525722716967650 92394416732574418 386398216982825582) (.w4 327819257963424714 44969636961526970 92400623254448722 169523491179136786))) (.seq (.seq (.w4 394419325969175006 111114752293448418 64813605662296134 280848343233004142) (.w4 246360997020369266 257207258579533826 8377172931715638 82167545833007846)) (.seq (.w4 292951599627443369 180076977370369106 137855696307953154 275079364678981038) (.w4 157705600997589230 270333318663573894 110129170146069941 21885351662000998)))) (.seq (.seq (.seq (.w4 34411529483127890 157282391721836814 275077380500033358 157708753133052322) (.w4 394428603308249478 361765720294333955 227788343034323922 110973706511261830)) (.seq (.w4 74527086535712514 113512332887399334 208789997829426822 82128573043507858) (.w4 111819415719190946 51301994998859590 90143707844380126 111959427249539790))) (.seq (.seq (.w4 92686002137797154 93526638912414358 274369531093256542 59324276679707306) (.w4 44686723460695374 161079246196247050 414830209012402662 8377211690233266)) (.seq (.w4 386406562184637722 6966679788489423 75456376668262 286762204124221262) (.seq (.w4 97324034110849410 109991520539451810 96061708945391854 44686723460697090) (.w4 161079246196247050 414830209012402662 386266683705732378 12601500857961167)))))) (.seq (.seq (.seq (.seq (.w4 292949288932158546 23151985004062354 47783347622579430 107880458394610714) (.w4 89160611232418842 44687333054555282 414830209011223050 161079246269001218)) (.seq (.w4 397278537455054258 116042111471002321 131382588190169906 82406973002296346) (.w4 44686448519610606 414830209011223050 161079246269001218 379334839468371378))) (.seq (.seq (.w4 87198996687430842 328132175046444278 406248005251966098 82406715180520146) (.w4 394429470915243522 108165063243836130 79311057383006198 72550417924950238)) (.seq (.w4 246360997090886910 227935136630515298 99440534133214294 112803040763513150) (.seq (.w4 161079245992305058 414404049266084918 406239015794454030 84374952702184622) (.w4 89160611311726002 358505824335899362 123501095488651538 169530702429235826))))) (.seq (.seq (.seq (.w4 382360363707996030 129978752054142925 382314703813152202 112662573723746306) (.w4 199920765555641402 228916480838273694 96056516326524238 163330843882493042)) (.seq (.w4 401604437054523914 84374978644871654 109151167241194058 211602170409194210) (.w4 414404049323500182 109004666188541362 211743036974891246 401641644399602406))) (.seq (.seq (.w4 329398911229175261 171780942131604194 75369875005975570 54257344964270150) (.w4 75648764688140774 401598432743720714 311527346222997922 411599431303107282)) (.seq (.w4 211743036702797326 398188002141219554 327849922676460206 381191496870470802) (.seq (.w4 160938491380697678 394428598730297826 23151731684977815 115195633722396294) (.w4 63686331641300214 329406096992052702 355198633941994614 0))))))))
def a1 : List (Nat × Nat) := [(2090,3166980789441773771497198414028123087216959517),(591,150217925476227525809643659),(2947,7637456503005568786479),(1556,85740317212297626997073788304718299165),(583,450238168181309875540828673204937165052447421941342616885705997036494227568119091600914784270),(1920,6496266036593800616699528115587670495493037027925205049490652233274798719525881782286),(2423,9408821376123850416267),(1504,631425589999636164842128531485),(2853,631425892231509926356793753658),(2523,859451978906126521526001040890340888622060934186719511428293462450204)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 311527341927901037 411599431303107282 296298437143636706 120545152740557186) (.w4 399064182881462366 89162372539550014 414413790348650350 386266696489446834)) (.seq (.w4 8796507762499191 399353431843212642 90568243848087306 89165572217449726) (.w4 169523491275351918 211742066083959522 411599431612705942 365541281414324642))) (.seq (.seq (.w4 111819475822510466 63412647687170578 211750389702921582 169530702429236374) (.w4 386266696593255858 131669354374802583 107887682529594486 124346920607192963)) (.seq (.w4 199787823572782794 224833938103535510 406239015970344054 176277854363298530) (.w4 302945065291550410 249785894206909722 249742218620767465 199780350415146042)))) (.seq (.seq (.seq (.w4 44123738963905646 181492229116855630 10204324763863830 311381695363088406) (.w4 308155534983766670 302940886187968830 92688033512885242 111822396648524126)) (.seq (.w4 82411306443680798 169530964514114678 394428599036882434 23159564431502054) (.w4 112247580935524042 63405530974855586 137819693018847106 30892624122289402))) (.seq (.seq (.w4 109995592143277850 116286857319088366 224831498536036794 394429208821042294) (.w4 41589244340504863 42436412800082338 75226693882416922 171771468230887238)) (.seq (.w4 90145778090183682 328139820321016330 54260398526113150 397375710919994454) (.seq (.w4 161079246172785782 414404049323500182 92678962908179982 386266073820367198) (.w4 295910238498302694 192884492335125146 175430222019767254 199918317333452022)))))) (.seq (.seq (.seq (.seq (.w4 113790251630136522 316172490738436902 91693405287818594 310970284552946942) (.w4 85923537367802422 112803040476334470 330813519055497254 112240975277921838)) (.seq (.w4 170086440952078754 311525722716967390 411599431303107282 406239016062234126) (.w4 199823841284926410 111816078414914153 135749934248427522 30895170890968566))) (.seq (.seq (.w4 406248005181309622 301960009079827402 378513661984575310 311103540166732338) (.w4 113087814003659894 59744483607126862 304205444773250302 335591158845475210)) (.seq (.w4 329406096727018242 161078966876181214 8376395418378902 92829020160601370) (.seq (.w4 386265828694764978 198517896258560455 8377306038607694 107887682577171310) (.w4 257197762143003042 156296885706097802 282014779066224982 171493854548665701))))) (.seq (.seq (.seq (.w4 195980055963436286 7960114407869614 169943959895343126 113928931783156374) (.w4 87753236411910734 24427237893942706 131390842929349486 401600519821533602)) (.seq (.w4 394421984789868046 82932596546415330 90429065432598850 87752854394578378) (.w4 24421018775265734 131382592229671790 170093652382651950 82406973010285026))) (.seq (.seq (.w4 401607082821365250 199823841284926410 133211582540361225 174552735843951010) (.w4 32018721615447198 115475111351354142 24430609640525030 75937283196128038)) (.seq (.w4 210764664625636630 397375144096247054 170093652382649462 82406973010285026) (.seq (.w4 112807193996897806 329398911527618322 100136722352112894 160943323140523254) (.w4 386406811083681202 414686549659331298 315894700783897658 135885736602174134))))))) (.seq (.seq (.seq (.seq (.seq (.w4 329406350118555286 406242091166927990 411599431516492254 199789120795906770) (.w4 363563182686677730 121389131154789134 93241100896636578 299985471080606434)) (.seq (.w4 131663590444707086 315886037894501074 414836002802567974 406248005438090754) (.w4 198943535944871183 181484292076406094 315886038168308502 774225844574106))) (.seq (.seq (.w4 302940886187975314 107880458490809374 414836307945130278 100419610479111318) (.w4 13590209900423906 337703282054725886 315897660083874902 82406973098500514)) (.seq (.w4 199789524519824898 78066693548770 257203886848279934 111819377193984570) (.w4 401598569835605494 75937863015935258 411589849540660886 169527549935291758)))) (.seq (.seq (.seq (.w4 386266073822991918 108445641707397455 285776375835723370 59322416959914362) (.w4 44129820512290354 90426587302921462 109291814736307582 54256984038777942)) (.seq (.w4 135885736657880842 112241211716734614 170093652202168738 311525722716967390) (.w4 411599431303107282 386260133871300110 120228065320315850 91693018707470466))) (.seq (.seq (.w4 327850824619459830 169523491205096594 386266073513791966 84514320071828243) (.w4 308288829440462050 135882790547432086 131380075698138262 414833387094084042)) (.seq (.w4 199782038290640386 386266073820367654 110133863475030758 340383066822487562) (.seq (.w4 63402983763027030 315889302092057966 100419674804005718 302950103474968110) (.w4 82406973010291994 386406562200628738 116180104828595727 88462936841202766)))))) (.seq (.seq (.seq (.seq (.w4 302940869024481958 107887845614095390 8377207395659266 399064662962580762) (.w4 112242164987669970 169530702248747426 112813756718853554 116189613619975727)) (.seq (.w4 108159059971218226 354176178209359102 93954529352426974 161079246048534946) (.w4 109013844224055166 411589604400496878 406251406773920310 401290020795788234))) (.seq (.seq (.w4 111825355635754178 110831500447392330 411591958084914294 354025407609908750) (.w4 414404826933038214 397982469716648354 302941462007582369 27936814680020527)) (.seq (.w4 406248163976359366 354454990261366215 308709027306342206 397800143790081318) (.seq (.w4 199789446927942990 92404965469531182 109151167241194630 414404049266086610) (.w4 8377207395659186 401641644399602970 406239015728131213 110275731326807087))))) (.seq (.seq (.seq (.w4 109852896092554318 224267431815348234 110981012209993378 245663245428395590) (.w4 6123010776832374 156157930629038198 317297377072714030 58479877774970150)) (.seq (.w4 47785791289633078 397938793944123746 23855144188191306 107878615853632590) (.w4 82406973010286462 8377207395659266 90284453946273050 44686723137734470))) (.seq (.seq (.w4 44123386638043658 161079246196247042 401604475475922090 394428599013420466) (.w4 255512357149907783 354730022860037550 22034631780273714 39767731791135534)) (.seq (.w4 77887321474058 257207258562106650 30191517804865358 8384697554110362) (.seq (.w4 42864394344148250 394428598935686814 301960670741637862 307731458263421226) (.w4 274967278791494706 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1504,345768759530483180167484622650302848688157),(1854,9371846814931700654177),(2161,344401980985796670832979706298709928435741),(2947,932306702027046959),(2853,76170997537734735910264861),(2827,41873501431678923133481750216755617808),(1745,631425589999568600401082441757),(2520,11816639066310029678756150296823877932546621403849448269145193460401414169),(1953,3287623309741564153662746207173369912895144026245874332405890342386467883348703465339980339191818)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211463065114447409 311525722669388618 329399503948679462 44686697364260678) (.w4 414402992949365258 170091268477748462 68481348795437538 406239016018316934)) (.seq (.w4 414825055044832458 386406811207537362 154609070115105506 108864349494116978) (.w4 311525761538791654 65523353304501274 117588926783760694 47782956589713022))) (.seq (.seq (.w4 90425199967415810 411591700443636846 322088559098137802 406239016074544322) (.w4 386406811207537362 32023577916582626 379785809782833154 109850495267572898)) (.seq (.w4 34137231295841358 111825441508894562 30191672404412230 113085327156390198) (.w4 329398812434175554 177401388740315482 50467036151089506 401604436822394102)))) (.seq (.seq (.seq (.w4 115206195000709858 42864394566962822 406239015810838030 394426056190794566) (.w4 410577264803261154 80716851647554782 130819513471533682 263672498331624671)) (.seq (.w4 28366453144097178 292945084303092818 129269623189086762 383450112592642734) (.w4 177410932111902334 354449943595257478 42855486774643914 107880458394603166))) (.seq (.seq (.w4 8377207395659266 44412730051210522 44685692374157830 96618469794581002) (.w4 401604436822131942 245669846706098914 354775811669306314 308857869601410257)) (.seq (.w4 244958840853826646 63405281818256842 114070455402571618 107878615853632630) (.seq (.w4 113228483055919766 329408488926555662 44687333076174938 170093510672189962) (.w4 386266073820369378 40752128475769574 397939399449849254 109151167158886986)))))) (.seq (.seq (.seq (.seq (.w4 354776421202594810 309131201289981161 107887682529594486 397657923723963338) (.w4 354735301492419422 401604475497028422 414404049323499938 386266696312761778)) (.seq (.w4 85930959332093079 115485423601388454 93954464833678390 160938491380696850) (.w4 386256869398876642 115478311420863879 44687251449386374 328132132104505866))) (.seq (.seq (.w4 170086428280300690 386256869398876642 71655469786503 108158218191834346) (.w4 396115975344296658 414827039041987146 401606820452830238 245701715596750338)) (.seq (.w4 46515404459938661 160943323140523254 222129767895337978 133210611927418778) (.seq (.w4 111818612697926890 112803040719218530 169527811792374902 110833604712270118) (.w4 23864429950870918 8377211690617850 411599431600385306 386406562046091682))))) (.seq (.seq (.seq (.w4 40752128475769802 193869440039202214 87752583547652418 337988575457518702) (.w4 302938171969448954 161079246048529438 414836393535278074 401597255931199726)) (.seq (.w4 201020407362432434 308148246210740618 169527549746162778 351323453601153262) (.w4 44688145022389062 309695856129682494 381194984382604398 169530702429228202))) (.seq (.seq (.w4 414414095244137186 401597900184292498 115165948145642490 131811483681097038) (.w4 160938491380703650 201020484413622566 378769514139157274 302940869029594286)) (.seq (.w4 394420266795338782 327712007029959183 304209881679725418 124342277524626882) (.seq (.w4 160938491380698826 401594678958828978 406249564356684794 386404019582602234) (.w4 24427236843563978 378802008802919278 59890228818027382 335591992148954170))))))) (.seq (.seq (.seq (.seq (.seq (.w4 398641257370948586 44686151945488706 169943848241531270 82406973010285022) (.w4 401597255560670734 63691210715114930 406242202883662390 386263282094246906)) (.seq (.w4 201020484671974346 187571192608915850 116322113298044065 377959946039530706) (.w4 354037317556832702 302940869026325046 414411041472842782 8386540131134898))) (.seq (.seq (.w4 245669374483705114 131777640401152970 133211518188853066 398510307980018358) (.w4 309695602743255626 245669451725874286 401597899884407802 406242091166925038)) (.seq (.w4 411591700443632338 414827202614463482 8805517628254946 267448501884750878) (.w4 174590380165109170 70680159126634 30751306589613410 42866962909434218)))) (.seq (.seq (.seq (.w4 35122663077555146 156153992414306694 35150495556504694 108868751662846821) (.w4 13019289619735650 775033328042210 5426242644410370 308288829110029502)) (.seq (.w4 311525761292769374 92396104683030822 396109206845590710 107887944618803878) (.w4 65518474399657474 327850596947920170 386259223347532254 156157865163467494))) (.seq (.seq (.w4 302949927026894762 272163154792885530 85923709163873633 170086441155757030) (.w4 63686228334154206 272119458139015746 396114905998232806 107887944618803878)) (.seq (.w4 35160975412375042 86915674858260913 87892195795995402 82406715180518506) (.seq (.w4 386256903767918354 115487472365379459 35117338395082998 169527549747732354) (.w4 396108528240766386 107887944618803878 5422161094487554 280102952911318378)))))) (.seq (.seq (.seq (.seq (.w4 27374337163858854 32025485010774986 25826220550462266 124202162930778114) (.w4 302948995004436166 411591696148140766 23866603221748730 280114338973429018)) (.seq (.w4 394417646514278754 413281598366580891 35678166978204698 394416976472113442) (.w4 141793382574500339 142501060041445322 143767723207495646 144893657475125246))) (.seq (.seq (.w4 166145061167632414 147427005282062398 148552943844921446 149678650479415434) (.w4 150663791424114618 151085995299774778 151508190585229214 152211860847792014)) (.seq (.w4 147145294087655294 152916063802953974 138701465576869738 138278811010531338) (.seq (.w4 138419561220342702 153478850525728598 181062990128550190 366554995483152646) (.w4 9360256311301650 168819726301598394 311391693817577494 153626498519211150))))) (.seq (.seq (.seq (.w4 172759967941202194 145737438065660190 369236352023072454 372608111898070034) (.w4 55100399632065082 103093330649353326 336720920018881698 50457187824240322)) (.seq (.w4 44685499066945666 85932616988568114 333058588429977982 47789807202675754) (.w4 396106732649131086 406242090989322918 302941921346654942 107878641491317214))) (.seq (.seq (.w4 414826261788566166 414403478040030358 394419678389799490 363701927310207714) (.w4 169527549981306322 92397603907907074 35116870341569970 412716177822952162)) (.seq (.w4 302948544292130166 414836393841857234 123332325693140118 183882253791992634) (.seq (.w4 54818039868097422 380067177231220738 50456934696166026 44684425296020114) (.w4 60905456007712390 0 0 0))))))))
def a3 : List (Nat × Nat) := [(2401,631425892231509926354109333520),(2520,39050494471375801546422122479782838411),(2269,82212084437607362563670033),(1332,82212084437607362496561169),(2853,932298454414516253),(2814,34155733423778432788078602),(1933,23097872007769858742242037687789150240),(2016,77077691956549384982995083),(2689,12655973589564512898932497759580440594461146245902185175187482),(38,85406996078010192059750082772415496202),(2684,6957641125335853777395810977173110223061414557760550184031008030856527882),(249,631425591033081674934463717423),(2584,631425591033081700774262194223),(432,758364935097079479529168546856448517342716675642516520790787400298436362095431009730887747204349490700946670018562637340408895717392)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 373309510076402053 341089443094406394 399062606660707430 35125103788493154) (.w4 302940869027498606 107880196277742874 414404049323500182 92397603895586318)) (.seq (.w4 386406562184637874 111816843053007847 318141870706728218 291115501459407630) (.w4 42152035293791370 116323079649952734 406248005076986874 135998699907386362))) (.seq (.seq (.w4 8805518712308406 309036737580966306 361914124432776425 79776903269434) (.w4 34833814946383982 114493492301333174 302948544135105770 113235870090472730)) (.seq (.w4 112802168798915734 169530951355674126 378489439580662502 272119998950343734) (.w4 414406708128719266 43570838326455822 137829773229493958 37936933228846202)))) (.seq (.seq (.seq (.w4 133211801916090414 42866116527063242 308291079719693770 55100399686192150) (.w4 336863345421519982 44966982638699818 85922850506343670 327858238023600518)) (.seq (.w4 169943848218332278 308991670677606878 107887944345519078 47792938007204562) (.w4 406239488520562830 309036132256262882 137853621861817681 42152035500229758))) (.seq (.seq (.w4 121389783849567198 23864433981074710 414828920593785250 84513933456780438) (.w4 414412682094390706 384288503227523663 322929840343023618 24425678736654726)) (.seq (.w4 130818946533884782 267613642087927458 44415264021095182 85651141949064446) (.seq (.w4 327860118928689546 406242091166927990 161078966876181214 82406973010283514) (.w4 112813352992312466 47792938007200742 394426241102456974 261115606947932902)))))) (.seq (.seq (.seq (.seq (.w4 296463689114261402 24419017273319662 121393602047443822 111828327916315282) (.w4 84514320186551562 406248005087471758 107878641724625618 112813352992321026)) (.seq (.w4 8805517286943462 283800815424701094 398218095623480422 109151167491681370) (.w4 160938491380706586 414826261731152354 92406807695797398 381234459152952754))) (.seq (.seq (.w4 110137051265573949 79776902087670 34833814946384006 302940993581941614) (.w4 109998907939433754 113930439613942930 414835835467793382 386265829009853434)) (.seq (.w4 88173409010361411 327858237983492490 169527811783987934 336902154950609190) (.w4 381613378416743345 44403964274345366 111828327977913722 326583920900908390)))) (.seq (.seq (.seq (.w4 112241529272347642 170093652202168738 82406973010283514 401607082821365250) (.w4 386265669742824614 336691449216314314 376263975232931070 378376759972793090)) (.seq (.w4 63688904052245174 378419709511019350 121389762385227141 44122575097111310) (.w4 327858259207588234 170086440952073334 63696373002342878 47782956788026534))) (.seq (.seq (.w4 381199678827471938 82414055207273446 411591700443112086 386266683604544794) (.w4 378094931805973222 84514320262311190 381199678827471938 406248005140808678)) (.seq (.w4 82406973010285026 386266292863708674 103233409831381734 161920724673956694) (.seq (.w4 110127495175408830 185715723916486250 253964107268038782 76356609612383850) (.w4 211603725290769618 55804890242556566 90143707811613018 114492629034011046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107887682269686778 87192047698256290 170091268477879542 4154476845011426) (.w4 414414194247008258 411587856596274282 395167475122113586 109282932636847313)) (.seq (.w4 215656650884850082 399530581861406126 357408377183218277 161079246172791914) (.w4 111828190573434750 42867125868766354 295622596067962382 327999632374038910))) (.seq (.seq (.w4 82964764523044186 343055395474047794 185715307517517950 57780489339346642) (.w4 115477439414345830 39761813296457642 3870407655359226 87892195713026470)) (.seq (.w4 116182290633141234 406248005076986874 311528888058319326 414836393535279826) (.w4 55804413544311958 90425199998077358 328132205068092850 89160680094110434)))) (.seq (.seq (.seq (.w4 386266597455766674 131632487693888230 396810656348316426 302945194303095034) (.w4 82406972878433562 401607082543492610 170091268478010622 35124055798649314)) (.seq (.w4 4011530829540786 97745151449432494 361769409734707250 346011088739308230) (.w4 331231479582364286 82971202678099278 83388961234555358 42855293292317370))) (.seq (.seq (.w4 376835373261456270 112240897931020698 47791705610723454 311525735535936750) (.w4 357265792893258082 395824188170906906 253973053812706678 328132213658551706)) (.seq (.w4 169527549791113954 414411037078127074 411587856596274282 11798556849810146) (.seq (.w4 73820470008679793 102108198516230186 162201911768059042 340517705308638346) (.w4 200483212969976470 90425199998863654 120552986789612006 71157249025962)))))) (.seq (.seq (.seq (.seq (.w4 329399503960091634 47792633267957262 90284453920845314 161079245923361902) (.w4 411591958219787270 16783305549753058 97182897183064178 121107819286563546)) (.seq (.w4 331230839405094954 311810749724953934 11754902583975226 292663630664630754) (.w4 65518212226163346 42855293292317370 352205071857157146 44405257049680342))) (.seq (.seq (.w4 68470246327126534 406249663024405554 121257425813701342 414833799402434050) (.w4 44685692672614818 90143707844381194 161079245923361902 386399947672202674)) (.seq (.w4 154746534598126306 16963680229726194 68480116412065862 211611211498065250) (.w4 50457144838267542 170091268477879542 47782956525359586 26811279662062642)))) (.seq (.seq (.seq (.w4 302941144167809026 414414194252387026 411587856596274282 17005843911355338) (.w4 109282932603555169 169530702429225442 90425199967415446 161079245923361902)) (.seq (.w4 47792938007202822 17005839642598450 149538183464423605 149397411726430378) (.w4 147849252108570758 146441838569263202 145456646103437370 144189965738774554))) (.seq (.seq (.w4 143064031471144954 150241600426414042 150945270696054714 151226728493293886) (.w4 151789661267234714 152634069018021770 152915526815518586 328696641181654746)) (.seq (.w4 153478459589463910 138138524324663130 138419625643151714 27803722174763718) (.seq (.w4 261283865297490266 166572032321333426 254536355708994354 185707803980541018) (.w4 145737262070567186 154048084049727766 143492202 0))))))))
def a4 : List (Nat × Nat) := [(2584,2832537678406309177004809082999273941130240047),(2930,5152356021560699208305396899495983),(2393,2832539045019329304437911805374506718366646411),(249,1058459718395740207),(2708,560821898512461353425773249951208241881104),(1804,77078319091770053714624559),(120,631425589999834323225732931631),(1094,87675194941361105297770381369258052601210103237602169547053697425641422956932181921573154027081888606827872796915703316260865135950132758419568419146823650041217032)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4152544057954585 395828891136103214 302941921346520258 311528888058319326) (.w4 111828594300356902 352207962054534290 328132205068093850 411591700443628518)) (.seq (.w4 386406811083279478 346008198472437835 78577822703742 346014705264694702) (.w4 133070909467722966 45672650114404426 307168474138611746 102108189666515382))) (.seq (.seq (.w4 64107878110792866 343050280113608638 16961549603772150 107887682529591974) (.w4 401607082595918486 50457140543032426 83389622626092594 200484003269250218)) (.seq (.w4 44686723167488354 161079246196247050 89169845640824142 394429371780375698) (.w4 185668450489936610 186694237570531446 23159724555177806 108442227059392902)))) (.seq (.seq (.seq (.w4 291825356162796578 63968661154243098 86908845969835806 109850495268493046) (.w4 113083089777134938 84514320213284418 302940164783148038 311528888058326298)) (.seq (.w4 414836393535279826 44131255074499734 46515442902960642 44686723168405934) (.w4 170082326577351178 386266073820369378 40040654266018534 241154921264252042))) (.seq (.seq (.w4 42855727024636782 34692123847757034 302938172020567034 363783259772759322) (.w4 114490691962085961 406242091166928250 156012593484176071 298020627740434718)) (.seq (.w4 34834463567711234 116323049596322670 302940869290167526 363745545942797342) (.seq (.w4 241155320608656490 107887944614485042 35124056101556946 386406562184637874) (.w4 116320842312755299 302948544050564890 113235956070952218 381163404491566606)))))) (.seq (.seq (.seq (.seq (.w4 87892196051714298 311525722945297094 401607082595921410 90425199972394130) (.w4 161079245923361902 241200662738185650 362196973986326373 23856067319890998)) (.seq (.w4 112241817125981558 401597715492708770 81558759707315306 337702504724367894) (.w4 49894774766374002 83391937731954458 82410765328917966 109994097804512402))) (.seq (.seq (.w4 44685692343100562 170082326577351178 311525735530566114 241158859968294402) (.w4 363783010924047306 385702140109069621 357269503805295890 70495469765518)) (.seq (.w4 302940868943490034 401600880605736218 81558759707315306 112100310890777110) (.w4 213857680967142450 109285410675557674 64114831661532554 202322725952357938)))) (.seq (.seq (.seq (.w4 163049682456356962 293794508748294466 109989802529589542 414402992893797522) (.w4 90425199967407110 161079245923361902 169526055217081778 394428599013420558)) (.seq (.w4 24429007658585363 42858158067092750 109293760239316426 63972255872648466) (.w4 173743781795792670 112102411116291534 84514320213287070 253966216063028230))) (.seq (.seq (.w4 107878641719648674 414404049323500182 111828190573825170 50457140543038610) (.w4 95070743999612202 81558759713080566 170082326577351190 394428599036875234)) (.seq (.w4 8805517490760422 302941113841025702 406916689965157406 396109210795312302) (.seq (.w4 131777893822701986 113798678255436470 53559988256836642 184586641516071046) (.w4 82969978667471618 113929829436298058 46516400711343154 111818694056412722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 401595494923052142 107884791811223054 169530702429236738 386266597573071586) (.w4 126430096879987658 370072732659296150 99437222710808058 406242091166927334)) (.seq (.w4 161084129654411986 160943409036594282 44686723176148402 386266073777898738) (.w4 185145163314015759 82266235349962518 330102598733341878 44686723176141282))) (.seq (.seq (.w4 401641395272615154 135746957700699757 302949699622866450 82273708632780058) (.w4 330102598733341878 84234185335181794 386265205895136502 196688621473606602)) (.seq (.w4 182888553055191042 21463388371222694 111821108068556202 113798656762645162) (.w4 185145150318251006 160943409036593710 411591700592659010 365989197866797378)))) (.seq (.seq (.seq (.w4 411838073935309538 114219499463055354 135745458774934382 169527549745631790) (.w4 96056778322947586 171351193133318274 91696123798957206 82272231047628022)) (.seq (.w4 330102598733341878 163795039994581474 130113901970268857 23996461295669014) (.w4 82969746683396742 369367468948787746 109154500405302022 160943409036602650))) (.seq (.seq (.w4 48909075437390402 365989197866797378 330104952396918286 414410779762692578) (.w4 374831372992588514 305480457460328402 361354451750554994 37929485680708566)) (.seq (.w4 84377705607791774 120967519929175222 302940869295287758 414406708128713758) (.seq (.w4 112806008519855210 411591700592659010 44687083908957414 394429470872765682) (.w4 358819964700568290 413990199030645418 200061739548217110 109002630069557746)))))) (.seq (.seq (.seq (.seq (.w4 109151167241202838 82264474453093658 330103221503599798 44686697704264162) (.w4 394429470872765682 22029318205713122 131525838031891406 297451935269722610)) (.seq (.w4 182890442773172770 131663942652204174 401598256665661078 160943409036594294) (.w4 65514643047778882 335319725512132930 414410779537249390 365989197866797614))) (.seq (.seq (.w4 411591700592659590 401641644399602406 115478616413899957 302937716423065850) (.w4 113792260863791826 126883206078602862 290975678465122878 169521635753264322)) (.seq (.w4 330665239403376130 161084129354519006 44544778801982898 27948788865902754) (.seq (.w4 365820797885950922 109151167462842858 42163275214291738 290978908282888767) (.w4 169527550024941698 112806008519855210 401607082588054694 406251321155464690))))) (.seq (.seq (.seq (.w4 126884911130910799 394952942579421906 4433271687158610 32028582601883650) (.w4 27944743336083478 406239703165111414 394428602976634050 114922224605243335)) (.seq (.w4 131624795399852754 1910889050088606 169527549912096366 112806008519855210) (.w4 401607082588054694 406251321155464690 358819964597545698 27940061820027562))) (.seq (.seq (.w4 114491254901769070 290978457400315258 169521635753266294 112806008519855210) (.w4 401607082588054694 406251321155464690 356562491132062434 302941315706203394)) (.seq (.w4 330666141628306130 394429470915236318 356428639576171679 111819265527581814) (.seq (.w4 330103221503599798 356453605952655842 413428872923647185 169527549973040322) (.w4 111397048871750762 10878122527030 0 0))))))))
def a5 : List (Nat × Nat) := [(2458,1434587953511232442049580487816514460914542310954008576025),(2944,113805963673647),(2947,9408771801888836034638),(2853,623984347024280567165039001632),(2940,512569139025686526859770339359),(2191,2832367522433280591781970727034549141187543057),(1947,628936109431924872952104304686),(2545,12606867889459105320161568427087647556562103541777),(13,512569139025686513116680405008),(2067,76169964290408869729673294),(2343,512554631915851167257089286222),(2532,6981933258519009115241078759819138279170267701422318501691177331853460781818286702623)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 330665239381092241 161084129354519006 365989197866797378 401603303173981358) (.w4 406251321155464690 375110657535978210 413560943122525442 82969970231551134)) (.seq (.w4 290978083670919618 406248005440187542 111828581187392222 92399072708331810) (.w4 44978188311405734 44686697402139898 386266073777898738 111113327510203891))) (.seq (.seq (.w4 255514659142828458 213973304280154 157280145689354422 254383145758821910) (.w4 300274300057885798 71234210694218 398931013204250126 8375196985007102)) (.seq (.w4 308570810948455930 111961647858390782 413841889863865430 44686697399389074) (.w4 44546827492592774 112249316333790374 169530702248747426 414414095244136926)))) (.seq (.seq (.seq (.w4 82308034220862182 386257367825714681 164319524159262203 229906010951062010) (.w4 386819054844053366 48346207363993278 107880475409581826 89159713734337174)) (.seq (.w4 120941317654260450 413849251400460374 169530702248747426 405573669805436338) (.w4 68051577428846065 386259210369443158 375957191287581642 125901857545072118))) (.seq (.seq (.w4 109151167241201358 414414095252008218 119532267477731618 405546027122633802) (.w4 302940869024483794 411591958361607198 88429282523688450 40753408412329438)) (.seq (.w4 137857483284749454 194440527998725066 297316166969010902 157704406793781338) (.seq (.w4 32160816141374106 322650967764043006 99714166482477826 252141112475847266) (.w4 114916018387223150 161079246053117458 169529259313006886 413841305474763946)))))) (.seq (.seq (.seq (.seq (.w4 82264487281762202 302949841491275266 3213565757696970 363317835710277181) (.w4 284641666880440954 406242091166927990 82263576804926102 386406562151607730)) (.seq (.w4 360643213626343515 135894678694724958 184016879629962466 266918699342179358) (.w4 109151167241194602 414406445915647258 82263576804926102 386406810928360882))) (.seq (.seq (.w4 389353661250840587 354026507065033562 126456775891291926 397375740958935426) (.w4 302940869228045414 160938504485669918 169527811734580738 394429371824277798)) (.seq (.w4 268322568491739878 324470994544037710 125901419450139246 109151167424040466) (.seq (.w4 414414095252008218 268362993826597154 131388957483537445 363322014589463626) (.w4 302940868924221450 82406973010292226 386264991488608546 398932536512588518))))) (.seq (.seq (.seq (.w4 302940869033921862 386397289140789910 120964126794878319 82273708858223898) (.w4 39764235473027163 411027251494191106 44966269936280930 327858388057001458)) (.seq (.w4 43139482656513922 126456475222617342 406248005217226258 161078966876181214) (.w4 82406973010292226 386406811308722466 343198627192220386 394421984694044558))) (.seq (.seq (.w4 19748907453197026 311389219917070922 22729746846392974 131390237312888090) (.w4 343192508220247742 65523576745299106 85923558839747838 327858388210616710)) (.seq (.w4 343051070368456578 93521987349973626 170086441132559478 107887931505578462) (.seq (.w4 82263576804926102 93567037576654258 116041583257527797 8937099063274994) (.w4 406248005159291490 82273708858217170 10208816532258906 279719965026753754))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68337922830306734 108158106482707514 169950522652166526 84375991963685342) (.w4 30895720564074454 406242091172178610 302950090334219698 386266073541579474)) (.seq (.w4 361073053832481119 112806712665115754 126887213132481390 114916018387495602) (.w4 109151167424041822 414414095252008218 341921824697551138 311914783612938982))) (.seq (.seq (.w4 250866203055817386 82405091674369306 343200999282904854 311524356812383766) (.w4 169521730343733538 137826706700446438 181492010095156506 413980265033043050)) (.seq (.w4 184024739428765462 63122239168121990 109151167241196382 169527812020055322) (.seq (.w4 109013745439672614 386406562135736410 116050233524261727 174444389555047930) (.w4 302940868924220918 414414095252008218 398502039055599906 169530702429228226))))) (.seq (.seq (.seq (.w4 341960368018501042 345410305521691069 44407619089014514 78040988354029874) (.w4 107880475652589446 63123278388601494 386256757740864862 174448176994560742)) (.seq (.w4 406242091166934734 311527969155621539 386255512189211346 398502189502933734) (.w4 130854135381691594 311948137266613601 111827739342343814 302940869186357882))) (.seq (.seq (.w4 411591958361607198 3177028216499714 383724285238282530 310969228057578730) (.w4 383765191297802806 383724256327830881 220749016338467898 44685524855891298)) (.seq (.w4 92397036665768330 327850678744321158 109151167241200786 160938508560575770) (.seq (.w4 311525722952896994 113235870090466002 82261158898894594 74286001671971490) (.w4 157837095367814153 24005154439893378 27940542553195694 302950021500834654)))))) (.seq (.seq (.seq (.seq (.w4 174562249196503278 30893165062718298 354029174301986462 302940886188889126) (.w4 48355887958658042 412162132079486454 3176113352150122 386266073594923298)) (.seq (.w4 59746424784983079 110972181845446194 398077985340858926 115197652202357934) (.w4 328139841563070114 302937699619247142 311527346223000858 63124218986442162))) (.seq (.seq (.w4 82261158898894174 386256302490591906 200739422019594982 32023888453773774) (.w4 24005540732535546 406239702984630690 94227890063125450 27942518321391166)) (.seq (.w4 114493651226263802 74242437842799990 311534828179759778 341923203438423474) (.seq (.w4 311991619220996186 174585019698971533 27940452370023246 113226601756437566) (.w4 250409443203548010 39765476711138286 5418395473216398 42855473610949206))))) (.seq (.seq (.seq (.w4 30753406909091026 74277501950304674 42860674970625121 112250308189294278) (.w4 160938491380703650 133105934989864370 115475802852366817 32018407937477862)) (.seq (.w4 311381695363350550 302939709519635086 108863890045087002 336717913471654874) (.w4 94228664123983102 130818010288032322 85780862865709218 341082489352037478))) (.seq (.seq (.w4 63122239168126850 411596291895797238 386399947644272730 8799616038316770) (.w4 65520071914488062 283807150474724598 160938504485675426 341923654297134614)) (.seq (.w4 82270569144320090 386406561975184818 100144917383252031 85921866622633214) (.seq (.w4 169950522549012870 94225674847195874 380771400676125410 116288416296013514) (.w4 133103809236506186 0 0 0))))))))
def a6 : List (Nat × Nat) := [(584,1135020914812657742),(894,61964827736545150900748319),(2940,42373584725916532005733673284143530015),(2881,5172556729236050129936939431346235),(2834,72846045759528561261535371),(2550,76169964290391274792009787),(2022,5172638438418865400958302796611723),(1190,23020390435305472541851093305468661290274677563396),(1906,5152356023675655188234508813205533),(859,5111679789259689359731185510891548),(2438,72846451610416181008523403),(664,631425589999838835072972734496),(22,9298091337444833894478),(2429,62568331280589480698585166),(2748,631415616362043231699851108398),(964,71939166873332556036956299),(929,4056957345925783571250973617274938),(1426,189218266232120167772015282347336035205148),(2216,9298091344044051144782),(527,9408974498507086635086),(1782,23204148707788703755670617203481109283606468067467),(946,23203568828507892312657625928404553304737935786012),(945,1557165140442470556144077342381120407002340052044622331932)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 394426056156843721 133067564030398151 55945142545223302 135742679864509670) (.w4 53562140242158038 74246680990779842 343050954404334198 341923654297133730)) (.seq (.w4 160938508780634202 82406973010285026 386406562200619298 354177470942445659) (.w4 358959650896555086 406242091166927990 82273708858217170 284688542111435782))) (.seq (.seq (.w4 379931989160562365 93520333859794418 302940869186358298 107887931513449754) (.w4 47783682657290534 284688542185095258 135718264315913361 398924420415951982)) (.seq (.w4 8386020386348490 302940869255564654 411596291991219482 82261158624957138) (.w4 126428404662869914 47785550921542114 405264028164991015 358962000018615574)))) (.seq (.seq (.seq (.w4 109151167241199514 169527812020055322 3168052012714338 284688546763180322) (.w4 8937472986258157 126737950229202114 297595030604686182 233696280944779834)) (.seq (.w4 46516284963620130 85921600334923162 397797953311934854 302940869228045414) (.w4 160938508560575770 311525722952896994 84516166811456210 82261158624964018))) (.seq (.seq (.w4 394428599013416858 125900835333375267 302949622379129390 414406708128713758) (.w4 3179154196465958 399108120184425578 302941092267367881 111828581187398938)) (.seq (.w4 229867692656887074 289855284761006618 76915573928302402 304768377566463378) (.seq (.w4 311525250208304914 47782956501242578 386406561876084618 136024069221163479) (.w4 414406708032515118 284641666936277282 262100532826541162 275216868054606578)))))) (.seq (.seq (.seq (.seq (.w4 42151610089669214 121256416607929198 107884530112080290 50325830570942362) (.w4 371201969622026582 65515227443954926 109291771565245686 109151429174175018)) (.seq (.w4 112241452019428634 90143707921713034 46240453563720814 170093901285228634) (.w4 386266073820369378 265367639614270182 127871512268833394 397938918662672034))) (.seq (.seq (.w4 109711716280634506 50324980124289346 44404041269322022 90145683601034274) (.w4 341791206372346378 63130064584648062 112250325593032586 170093652202168738)) (.seq (.w4 169527812020048354 411589363923880230 46234775336060238 399108124803672802) (.w4 185710479846087745 257206691353919606 185675296329111422 379780114656198774)))) (.seq (.seq (.seq (.w4 113086044599293114 211602106035407270 8940183047048298 295209279365644886) (.w4 112944405024280082 341790235773963526 51303726059162690 46520266319922450)) (.seq (.w4 307162319303149338 82966706014850058 87901030537431362 328132213658551858) (.w4 3168051708112150 399062782616605410 411589295393670434 386265828991242962))) (.seq (.seq (.w4 89169699493545759 295200749560596254 53563007766832626 284642981199555662) (.w4 3169898544039246 406248005131379350 386266683705725650 347836564796189414)) (.seq (.w4 414123892842241906 126463660949972282 30903335541085294 114923895358433174) (.seq (.w4 81985177253259542 83389532477917458 44122557669902894 112810513749837046) (.w4 43981815982393790 330672803045377266 109151167241201826 161078966875663642))))))) (.seq (.seq (.seq (.seq (.seq (.w4 82264539105668530 379614282925550538 341925376705375570 308578679335357634) (.w4 169530702248747426 91693916185898498 44977780219380982 169945428789496202)) (.seq (.w4 82404309926875618 330675289829476114 291407794318453474 109151338980379254) (.w4 330665243670818074 85780862890091666 169953077970805862 302947878425633347))) (.seq (.seq (.w4 341967003742966482 273247969002717285 8797035807048346 302940985011932862) (.w4 116083334704606490 302949605239366681 394426902299356442 115476395921418823)) (.seq (.w4 116042051675688170 312933127833724490 111398951258493798 88179168587620922) (.w4 302946860502157446 311525722673065474 44686697364263634 85921609253849478)))) (.seq (.seq (.seq (.w4 161079241745572966 63686228260751950 386264128200189074 245209307236477898) (.w4 71144015463230 310970284613903206 30892594106801750 119561970395054334)) (.seq (.w4 111960514193067542 207106709908558694 84514320114193494 84243539703702082) (.w4 44967626880125250 63686331343373558 112248199639665798 169952914713813410))) (.seq (.seq (.w4 92829020251558366 169527811734571298 386407335219366182 379332769294134218) (.w4 113932170393890054 330672781569886502 394428599036872994 129411511619464455)) (.seq (.w4 244821874044898870 398504333751159866 48355724955287802 414404826844568418) (.seq (.w4 257197762120191070 112810599532659274 65240332076779382 86908721559569638) (.w4 111825441747833598 336715813213505982 92819395229845250 135745299767562978)))))) (.seq (.seq (.seq (.seq (.w4 330813901323438710 330675289599321234 386406811285131986 337991744943204579) (.w4 302949819754948834 344880627944590366 311533552451653394 336715813213508306)) (.seq (.w4 330813901061032566 92826426033508834 330665243752597794 386406811285138866) (.w4 131390095602130675 169530702429228822 329406186920414374 394429371824284854))) (.seq (.seq (.w4 42163428857195234 130826733316541622 94227891209441046 414406708032513610) (.w4 330672781569893878 394428599036872994 192317779990718027 111123871513912126)) (.seq (.w4 302944253417426002 92829020479884318 169530865645979938 48345253849664618) (.seq (.w4 135788284083250358 110974900799611709 114208474131270526 110136832369164390) (.w4 8808254334373650 169530702248747426 330806878817160358 330665239505347730))))) (.seq (.seq (.seq (.w4 386266073543290290 337991744943205439 302949819754949694 344458415479524382) (.w4 164316019245647198 87189972917757426 341923727472659346 83389493893211322)) (.seq (.w4 344887229015196918 169527811784119010 87752656828434726 386256547582911634) (.w4 135708785312476106 8807713180159034 341784312732265754 82969974316926842))) (.seq (.seq (.w4 87752656597223746 344457663608458886 65520054955607390 344887229015196918) (.w4 330813901152260834 330675289599321234 386406811285131986 114491233502799347)) (.seq (.w4 135886037497482474 44686152066206126 344887229251783178 414406450210742690) (.seq (.w4 341923203438420630 411589295410324666 386406811285136566 171069082204022347) (.w4 343055120478440190 48353852117297646 45057794 0))))))))
def a7 : List (Nat × Nat) := [(2826,76170591758965191864451217),(2165,41875448775762014821134453395835412526),(584,138552357429326),(2349,113808715292750),(2429,8855369496170626555982),(2340,119860659757134),(343,104089714515559970479638917536699624753449105257267115107354886222)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 161079245935683061 111818449359544982 329398769715717306 394428598730173874) (.w4 365428721007307494 202734295666724346 46664779174450302 81558721058638386)) (.seq (.w4 83670994557666566 87759919354680138 311524945484647530 414404044957099190) (.w4 169523495575294434 386266434315952546 19884344951909322 244823939981836718))) (.seq (.seq (.w4 165859269633183338 162062608790260898 105352161411272338 109144763549031222) (.w4 104219041512359750 45249870654145782 368392773200971010 172058732868473314)) (.seq (.w4 44405179547855022 302941564769862890 245141308247970514 266204961408619545) (.w4 358822791723287602 135460775586628278 135046349721508662 367830020912258790)))) (.seq (.seq (.seq (.w4 112243170032691374 44544778767371294 365989189276600602 404131827451494638) (.w4 406238826991784658 360476458410519498 286052993152781234 234410684380553634)) (.seq (.w4 394428603308249810 394418119233281015 229199446119719875 111402116794621246) (.w4 135470881644675766 92684365837569722 111819368624623358 2193996255274094))) (.seq (.seq (.w4 95071104800859110 45249870654145782 406239016029062402 135320016542437858) (.w4 386404019354545374 129807715003607778 404277276616632050 334328730560827066)) (.seq (.w4 234399646254565242 109151257613110494 367820868335381786 169523328029494374) (.seq (.w4 365989189276600602 118124141238102754 178675048354751142 224832099878504074) (.w4 93389749618942586 109145347519358706 44685962944251718 44122815407391986)))))) (.seq (.seq (.seq (.seq (.w4 45107745934345442 109991262889640174 194290033480632898 81984610272482070) (.w4 131247515490387182 135331492602912170 386263281866190046 399635030241160138)) (.seq (.w4 321382208945458942 365991281195683594 109151257707348206 411730878826491162) (.w4 394421984686050526 252139854383325863 78041336155803282 8379053946904994))) (.seq (.seq (.w4 283281416436526362 220890849062489785 321382208777038178 392731352396009226) (.w4 111821202436328574 109995871498609774 44686207820705206 45107745934345458)) (.seq (.w4 234403202822252706 169527640117546206 386266073815387166 73759911751095) (.w4 300408216904472278 135038472640867554 44687333082342966 45107745934345458)))) (.seq (.seq (.seq (.w4 112812339211993326 164603674682921754 365989189276600602 302940980968751166) (.w4 132616176938586834 109151167403074982 90706670643784986 169525458034033926)) (.seq (.w4 312132601805744866 42161565964116313 312089501475078538 2187708290368182) (.w4 115909719091521698 394420253689979298 76071638519813847 186978594543969474))) (.seq (.seq (.w4 132654559741152342 68057280912763586 65514643047785894 54538209906722682) (.w4 70019668604683510 234409455960261894 367829823341404662 126322098552640070)) (.seq (.w4 169530638106040022 386406811285135778 4574700950694595 132651729609363090) (.seq (.w4 135471585845781502 278314660435010846 112243170032691414 44685816922704926) (.w4 404127953703732466 169527549749046554 312337949568347574 351491879441072822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 356567594479452262 312089501475078538 44544778811146302 234410684286707874) (.w4 386259210361441502 356562546986560458 302948604520763066 111819115011052242)) (.seq (.w4 113792990963411914 4574606479140942 372746590253293310 68050623808219338) (.w4 44969052891719078 96054828354438394 172626514677530862 406242091169679226))) (.seq (.seq (.w4 312370710478393098 172486125082184126 90715565629449326 205696323981214982) (.w4 368383913059097094 44685503361386778 302942617313805554 367442189916122058)) (.seq (.w4 305480131148977581 7955673376424066 273668094114338850 135460775629498262) (.w4 126323881008638106 87755091927573166 278036922275138666 115906657155487446)))) (.seq (.seq (.seq (.w4 44686207796317302 45107745934345458 406248005431132398 44263295226292454) (.w4 169525458142046370 298551963534044106 135045099841718178 43981811684936822)) (.seq (.w4 406248005431132398 169525458036001798 411981293914761954 408776800340353414) (.w4 131237847740121090 42858613274646750 278315863013664602 164595935133903062))) (.seq (.seq (.w4 8375544927029062 234410851826600966 323356712620983130 406242091228930466) (.w4 365989197866796398 386265828991242962 154609346103384887 281698579436994562)) (.seq (.w4 394429208546705538 242151417244789478 6123058020291866 8377305971621890) (.seq (.w4 406248005212646622 261284230610199271 112248951130626786 394429208546714018) (.w4 413145718462655935 406239015792746122 169528172795069402 231697486159618466)))))) (.seq (.seq (.seq (.seq (.w4 197106634263430818 35818826841527670 492592066270394 32440976781410306) (.w4 195279065719047054 34692832665346438 314337315916812674 404128619461148910)) (.seq (.w4 112528867015074790 412056218537886914 32589664459234633 6403575194391642) (.w4 4433254542942550 265501480333804634 27092831974921386 36108556709200078))) (.seq (.seq (.w4 129841296031416946 109858183200571462 163892015747239682 201749498329500786) (.w4 409479727738718362 354448672363972506 172477225976794878 278036922275138666)) (.seq (.w4 109145347562216246 44687333065558106 43981811641550066 8375257136302610) (.seq (.w4 44405179737648410 234403202786723050 135320016707587078 302942617274100958) (.w4 245141308240505802 85077909993759013 112241589760495358 65514643047779358))))) (.seq (.seq (.seq (.w4 108297752881464566 267194126917895486 404131827801722634 386406562099434194) (.w4 262554955543718858 4445709943120678 112525225017675518 328139708567719018)) (.seq (.w4 24426108412960478 245098469905605550 406242091185940742 44687053892683118) (.w4 45107745934345458 411734675601565858 169530637848609626 245141557348475298))) (.seq (.seq (.w4 220193281746994829 61574543146163094 85082058827700970 96054828366366106) (.w4 216953072493987478 92401632461005646 44686151904069514 51303725859538162)) (.seq (.w4 386265205894612198 113786866190101222 4580129524089262 313356023244066410) (.seq (.w4 406242241517657502 70019668660258958 404129074391484442 318002284291238118) (.w4 225805542 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1204,13892329550),(1789,5172611206759651278034421122719761),(2288,4612194978514749071377),(2012,42373199320510913906662483456286113821),(2217,958242063857206374852249116689),(2598,6110751314453475526803566718265800529548001297),(2925,7379400270199789461582),(2909,2596457943597007050235207833853968),(2233,212357466675644128208355330186537651789850),(1741,76169706117063228158386254),(1454,2687559699070590880846399265336863085214908448),(1722,306881874971230223539184500803968526322417923336959947702432407393972646709007807092694452904083233144885)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204283851155244257 81984610272482074 244816780192974062 44686152078395970) (.w4 302942617031869682 242467300264192738 220750798792895853 242424457846918802)) (.seq (.w4 135047011022996030 204291646398469818 109145347609267334 81980946365744966) (.w4 8385049660818670 234399728195677406 67915083206430470 394428599037008694))) (.seq (.seq (.w4 154468555934771942 108166146452168534 131246931337879366 67346219135344498) (.w4 108309894720325398 42857999289486442 328134717753855742 45249870925599202)) (.seq (.w4 44544778806035714 169527549859408034 225719534847470538 21895281603976457) (.w4 132648383560754142 62990254666618294 225676696732634770 242428808705543274)))) (.seq (.seq (.seq (.w4 135326574841628554 44686208073010206 45107745934345458 161083300716161186) (.w4 234410851826600966 386265828991242962 231307119623969591 386257517959251782)) (.seq (.w4 161499401151355627 331087091080825654 278451094317893554 400331790754580238) (.w4 344177649019850426 75226186939442582 90708491753687878 404129074391484358))) (.seq (.seq (.w4 47220732663636386 343332545345555622 370922143962829278 411735002087360834) (.w4 109143281618322958 164603674682928410 44263295226286802 394428599013419170)) (.seq (.w4 71346136721711 42151941148585070 400478872054206206 112241589725105930) (.seq (.w4 44686152238435358 45107745934345458 108304650933840034 169528172639628726) (.w4 394428603308253602 400895548472600879 409793711389343982 111403207831788417)))))) (.seq (.seq (.seq (.seq (.w4 368380631598703694 108298848097995034 406242091228923198 195977371334673774) (.w4 76074649262953622 351495925555728018 183596174686882630 336015669344015142)) (.seq (.w4 96054712381671954 111828499466618102 113929829730952166 302948763330087358) (.w4 44123841961335606 169525458332878050 269559697343064802 310826304688165262))) (.seq (.seq (.w4 406250981530602946 44263295226292454 113370027624957142 197814088414336150) (.w4 132657587694405746 135041101242509062 161084069299557474 45107745934353742)) (.seq (.w4 411728881582279338 92828706870070378 370922135350086822 86486612059038114) (.w4 234409455959213286 400515744492753618 247769441352221417 111397504041426886)))) (.seq (.seq (.seq (.w4 368380631598703694 108298848097995034 406242091228923198 195977371334673774) (.w4 197814088414336150 132657587694405746 111819415663879942 87753300852026590)) (.seq (.w4 86486612059037406 400469581865485542 172479394890064870 370923904944907374) (.w4 96054712381671954 411738691287450870 386259210361444870 37514801315556298))) (.seq (.seq (.w4 492604856795434 25826130149310466 68191095116340098 197810665429871734) (.w4 409761202474390978 351495925214675334 101554495376002218 404129040030697882)) (.seq (.w4 44263295226292454 111825802272115878 112527101884565950 328134717753855742) (.seq (.w4 90716630944256482 44687083910006022 234410852123477234 394428598811435426) (.w4 327006953876794751 195982611529272258 79527791756278 409900269365036954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42163391182081722 183596174962265866 336013431521086590 369517595322164334) (.w4 50456388984316902 63827382329871174 44122600652735734 45107745934345442)) (.seq (.w4 302949776691243170 411728963295063322 234405766627789990 370960871938134738) (.w4 365818607190612053 293513351385779202 287602050694843498 78889553578757234))) (.seq (.seq (.w4 22730433931447914 364162372344680122 109145347764987286 104218654978541434) (.w4 8375257136302610 44263295226292454 67909194749252066 65518955276075138)) (.seq (.w4 234409455959737590 394429208821043922 359377300841016034 156299703484353474) (.w4 220063628071478 271559093379468382 101554495553608962 111821108004718914)))) (.seq (.seq (.seq (.w4 7784704819407818 176141253854561186 319131212032190926 26811468671163106) (.w4 112520908537266178 278036922087967850 90708736676407274 47222342975292678)) (.seq (.w4 131241841819714414 44544778777597074 302942617191262370 359560886280858906) (.w4 194289492249748897 331366972598324510 129836026043371074 241588128784387522))) (.seq (.seq (.w4 78634577232602 42432990796259174 30892611320745658 131237847561080586) (.w4 370917007140656274 108298938479217230 65520454440529334 44123111753843958)) (.seq (.w4 72974524542944482 44405179436565766 404127953703732458 386266434496434898) (.seq (.w4 136140901979597542 223708600853144514 67346369621331662 365989197866797738) (.w4 116469452388773086 169527640218866130 386266073815387166 136176115308997731)))))) (.seq (.seq (.seq (.seq (.w4 131950721925061118 136597936847261390 65516855084526690 365989197866796358) (.w4 302942617349325038 300829823925300506 394429376353209450 22037246713637602)) (.seq (.w4 343614737727295050 104218405945021846 45250081107543286 114076536996955394) (.w4 399952545438835182 382181800341087349 44544778792143714 97602790392792746))) (.seq (.seq (.w4 160797758071047430 124450254139232986 22025827216862614 154459464585649994) (.w4 7257144200471198 8379053946904994 411842592240905498 32023407338394906)) (.seq (.w4 8383396057252014 169530637750709530 22037246631715234 24140454477106762) (.w4 105205432532935326 165161663940597682 383442609333939302 77478296093134122)))) (.seq (.seq (.seq (.w4 108020048899023342 369513618304866522 50466787100134938 104217602672494682) (.w4 44124151161095602 288450727677723874 99434340604513414 96060703945729286)) (.seq (.w4 300837550463452406 160515269812357018 386266073594932662 112103342279994086) (.w4 267057100189932258 258751342125977938 70590214642766 112238286569807686))) (.seq (.seq (.w4 30200588683119646 394426056190799070 204150212210698982 131943704086647346) (.w4 78040975355748166 109988278046496982 75226242731552118 90706670643776402)) (.seq (.w4 365989215047191254 111819377183232474 160515269812358150 333480513158582994) (.seq (.w4 394428599037010278 188378208573762935 252842695597826230 156013508293369546) (.w4 300271198998298750 38667627099522122 0 0))))))))
def a9 : List (Nat × Nat) := [(1722,91057290352188895288853775837738573969),(2925,900805696642883662),(2840,5756032745218413174862),(728,64306576922158856668840019809040375953),(2909,77078319028726258752823374),(274,957889159774491558455542737013787475109172446879156041190505747343628579094388765)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21892373909152297 241439317035781838 44687083972529322 406239016029062386) (.w4 111825115095965702 302949776711558406 411732420720798818 386265828991242962)) (.seq (.w4 385553671799352695 408919603895144222 112242023515488950 47501198026935326) (.w4 44544778806035822 288446681449965730 333480891289635974 305049448856355674))) (.seq (.seq (.w4 409479890884431526 68478033378356506 411732420720798818 408959744693572306) (.w4 302807896942650561 352483248006825786 81137161546569862 60025898182313850)) (.seq (.w4 61011837989225702 169804686742848774 77337558459949550 331056391994288870) (.w4 65522541793055942 44123034444432630 45248964439770338 386259218818991362)))) (.seq (.seq (.seq (.w4 107314596246492359 187116463143978354 217374091106522786 109996700240382026) (.w4 111255074116939110 65514686032317558 47501198042663170 44544778762128366)) (.seq (.w4 399773638488959138 267194148458537454 136457392764948266 160516279039503582) (.w4 394428603308256694 356137457921994087 136598211600515694 136457194915966326))) (.seq (.seq (.w4 302942617349325038 112809899601767706 411737699212665190 269700413356583654) (.w4 27945559287730574 127019738623574410 96055335304763194 112809899830608110)) (.seq (.w4 394421709683887342 286052820457990882 259312892135023034 406242090993259578) (.seq (.w4 365989197866796358 160520350544243934 411737699212665190 386265828991249506) (.w4 124491278609325259 369657061603482242 77759916992433782 302947599220021046)))))) (.seq (.seq (.seq (.seq (.w4 44544778813639214 43981811649939186 45248964439771666 44826262363243778) (.w4 127017917641329798 169522331260095658 332820763493346586 44687333071591573)) (.seq (.w4 26670897673897202 9640825310871854 29062834671256506 369658882434338258) (.w4 77759917118000758 203861591315254138 113370882620592742 387807125034701350))) (.seq (.seq (.w4 101544393726954406 45248964465723122 170794187412669698 170649408141857494) (.w4 333480500253368326 300832765955213438 240594612640885858 383442905634899866)) (.seq (.w4 109153198864664190 50459562909052186 44685602487734738 44122768356476146) (.w4 386406811266254050 40744479118699234 24427375272860698 127022414513374062)))) (.seq (.seq (.seq (.w4 404140095337073782 111819377183236514 300832765955220742 44544778806045794) (.w4 411732420751599778 239998987920288714 65520127777638570 48907726817659138)) (.seq (.w4 92264592720856310 240074758358763646 259034436426862369 111956678738772778) (.w4 261287434448077010 32018906212672366 273252753596285102 101545523089048234))) (.seq (.seq (.w4 404127953404364022 30894213114831266 394429208696786730 70449258891291362) (.w4 77340238787971146 240033780139759386 209348944616953506 169520639102490426)) (.seq (.w4 44687251441780550 170367628405179634 112809899602022870 99011638515141738) (.seq (.w4 411736702986693730 386406811166903302 70449258903218914 293088098132371354) (.w4 44544778811148378 293132791480650918 365998208818550845 333480500273549778))))))) (.seq (.seq (.seq (.seq (.seq (.w4 339857637828403558 163473462590514369 91271394576763702 203867196225037754) (.w4 400894762396616818 75227668914179870 44544778801974086 365989215047190470)) (.seq (.w4 112809899602022870 99011638515141738 160515175230940422 293133040877775586) (.w4 401034928369772421 293089988141460830 404127953467411994 288446681820504482))) (.seq (.seq (.w4 333480891289635974 259312127644339366 160516278952201934 270823057678216630) (.w4 124482740319495898 130254952864220858 302938137591743058 109998744580592338)) (.seq (.w4 131916891830823882 114077860023315146 75226243046116382 90708491713841710) (.w4 404129074391485142 92262226302149026 67912222724525062 293093393801611014)))) (.seq (.seq (.seq (.w4 96062516536618082 169529473827931382 386266073820500434 110699631811798747) (.w4 20903492036926162 406239015970349094 169522374306373638 260408376165732818)) (.seq (.w4 254528856807379290 339816848344686234 32023132547255974 356147134237573854) (.w4 349947933090054810 133357714717216542 99016736636081978 288444924904680546))) (.seq (.seq (.w4 160516304807339270 112250479969775030 169530702248747426 44544778806037038) (.w4 365989180686403314 28617460876126946 298020722127732746 136586675216918486)) (.seq (.w4 136170944028937358 109145347458018770 112808288941050538 8806270051361126) (.seq (.w4 50466954668739822 134204364250744054 394429208696791458 319130227605351138) (.w4 305481668641105858 262124304382504242 131945563624899638 339254061703040798)))))) (.seq (.seq (.seq (.seq (.w4 81560799964892698 235667219973735690 333480891289635974 116460540151144950) (.w4 44685692682048474 302941539277014258 386266073815388882 242847267432471299)) (.seq (.w4 13863388120554482 8799424051478590 394429208567677722 374574068911873011) (.w4 23996766219610070 218076764854364858 127017513891600150 136589892153449458))) (.seq (.seq (.w4 248898403846922050 342487493345741566 305893199602323238 112243603790433518) (.w4 50456389261003806 44687251441780602 45107745906689266 235677489279346850)) (.seq (.w4 300829823925555670 302941539246738538 386265828991242962 286056313207036675) (.w4 302941539314502686 386406562184630994 324329544362531535 118571903288804062)))) (.seq (.seq (.seq (.w4 208926882428816850 385269293240488970 170797507093008158 111825115095962346) (.w4 8946075552654598 44685645155608838 127016290103657714 169525728699165978)) (.seq (.w4 116430596970982346 127021091802655678 134205760451972126 169525728699163042) (.w4 130222870829935562 112097532062664898 270145812915490594 26952373872296082))) (.seq (.seq (.w4 352065191353350 322218481737203734 25826121559376614 131942037451910282) (.w4 109148517234451670 44123111809419354 45107745934345442 300829823925557802)) (.seq (.w4 136166876879061246 243549524457884970 81567727879392494 133358947245819146) (.seq (.w4 44685692682050306 302941539277014258 386266073605149394 165440334513085195) (.w4 305058880681881070 74395302167438 136586447892589946 243582844700793610))))))))
def a10 : List (Nat × Nat) := [(1705,5172640917623047240283919052300426),(2925,85771168784462),(1788,39879760857481439648886434368539975697),(1728,918840436117479502),(1715,10060706585677715594501741989077039),(1282,7527055284283351244878),(1730,169937235697612929588079490962295847497800424472396329709076390692762955316271451921802232559633098142361860540956688)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136175277683576045 136450503358490026 44826262384872566 44686151902365966) (.w4 411730848976536818 300829823934470698 302941539246738538 169525728699154686)) (.seq (.w4 45435061372267802 25835162440901577 110130703169561270 244258915790818842) (.w4 136175277565216058 136588676966190882 203588233825035498 92256110211172486))) (.seq (.seq (.w4 133349042989370534 333480921178381058 235669827105923430 406242091166928614) (.w4 55803953939682002 44544778762128198 394429376144156834 165866406900116194)) (.seq (.w4 386260468602833494 165864187538741883 135050215176478330 44130447587613306) (.w4 44687333037114594 368385287448626418 172054399265475754 134198093710305454)))) (.seq (.seq (.seq (.w4 44263295226286802 165906106591291554 302949781244808957 386399947946003486) (.w4 64952242980033127 291681285959263006 302941564785199010 65514643047781074)) (.seq (.w4 44544778806035866 411728967589505186 386406561942276674 324329544362526519) (.w4 249038947915596510 223141368814444866 334887170735540014 44544778786637638))) (.seq (.seq (.w4 161075397641045674 8939650540045634 165721929822306962 81984610272480358) (.w4 112812266020472046 169522400124805538 334931830106030470 156149031494689737)) (.seq (.w4 334888858979477418 165721929504457094 165863178041754826 164595935389092966) (.seq (.w4 160512456277821722 369515520895160038 44685645432294430 394421984744768754) (.w4 361210449815835243 134198093940458906 109153198938334182 44544778762136858)))))) (.seq (.seq (.seq (.seq (.w4 251896956587681954 34692832679363569 8808688039821706 232112388262931738) (.w4 58063373129552378 135038704664123730 50456388953775094 160523670455518770)) (.seq (.w4 406242091228931046 365989197866796398 134198368589389534 251896956789531042) (.w4 302946173376859357 96058509468961822 160522274573190390 64997327440514790))) (.seq (.seq (.w4 21051157572693353 43148437612339618 59744963545246666 110690603790043026) (.w4 168396010543191594 261290930646225598 374724259432826358 44685855796432530)) (.seq (.w4 43981811641550066 411730204434697242 43136313016128298 115897740798263954) (.w4 172475774232635286 90715565629449326 111827103602771206 134198093839146718)))) (.seq (.seq (.seq (.w4 310443751945343698 31454831117540813 38081162197803318 8946075447273386) (.w4 34129899675790618 299146255680908234 123926455947693150 43981811625952666)) (.seq (.w4 8938323113355526 13734302559306954 115908018636262686 44685855551465366) (.w4 131250272868173042 64954472186184574 336015669344015142 365989215047191058))) (.seq (.seq (.w4 278030320832024250 160520350687498858 386266073594924774 110699662026907959) (.w4 59754447833467894 44123111990955054 23151589621695714 118153933997944090)) (.seq (.w4 356561963980237534 44544778768549186 31458834087871990 172475774232633974) (.seq (.w4 90715565629449326 132656251879359750 165867614838791158 134198093839148006) (.w4 299184503776416466 25835162440901577 68191094844235710 53703135160377654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 310397490615101162 135048501389364446 132645355526883126 336014165960498166) (.w4 406243822015554670 90706670643775026 160522274573714694 411731617478939106)) (.seq (.w4 394426056190796774 406672742041365218 79076827406686 156293810656579966) (.w4 358811384355302690 131248408810553406 112249170188373214 160936644433479494))) (.seq (.seq (.w4 109153199039644994 30893238092760430 165863263955526574 112813494641037062) (.w4 164603674682927318 365989189276600602 302941539085651710 386265828991242962)) (.seq (.w4 333762224341035035 238348589639206626 115899918032380002 135048643234042470) (.w4 107454612166085750 44124189839133354 47363080571520226 369516143707368886)))) (.seq (.seq (.seq (.w4 44685645432294430 165863264232080626 92397603803696902 164603674682921750) (.w4 81984760380068306 386265205894874350 213122766216702694 177406078885766894)) (.seq (.w4 50456388936730522 365989197866796594 386256856481337822 251435624623483622) (.w4 13730643558343702 316311553386152190 115905046159360734 361206219198235614))) (.seq (.seq (.w4 112812279206710374 44263295226286662 48909608294755766 30903047797933302) (.w4 165863263955526574 323348474897174278 386407171984790226 13308279699385290)) (.seq (.w4 6550119486918082 300133622707332842 8796159697947698 115908370660263838) (.seq (.w4 92677618380377786 63827382345337886 321374997788165442 406248627951174326) (.w4 135324156905465166 44544778805121490 302942617231887466 161085078761835646)))))) (.seq (.seq (.seq (.seq (.w4 45107745934348006 394428599013419170 177404545647945779 76357047481344338) (.w4 63826153970665286 386265205895136502 13722946946898259 115904281778659958)) (.seq (.w4 278037957175084018 165863264232089626 134198093940461318 109153198938334182) (.w4 44544778762136858 165906351202576546 115899918032381569 365989180686410406))) (.seq (.seq (.w4 323348474897182134 386259098692293330 367256895294254026 314620822095076758) (.w4 115908022760975206 346988984216528174 379086756696493754 101544530999314246)) (.seq (.w4 45249329503603602 323355621723145474 172057508821796998 44405179735805030) (.w4 367826142559143146 44686985189855814 43981811631064306 47370562356324514)))) (.seq (.seq (.seq (.w4 135050185158232522 302941539085656742 394428603308249810 13872295649904859) (.w4 71418896917566 24419017357597722 79731921441194862 285630218273754878)) (.seq (.w4 112812279206710374 43981811631067718 160512456277821722 369515520895157570) (.w4 44685645432294430 113932170452600050 411732583884589646 394428599013412582))) (.seq (.seq (.w4 339108960443080631 323349277948052726 336015815349441234 161082772364399398) (.w4 45107745934348006 394428603308255394 42158559419336503 251749355865837310)) (.seq (.w4 135467514191878481 323349278001145606 48918674728233222 88183205558551798) (.seq (.w4 278030320980922986 302941539094044598 369553497054578486 25835162440901577) (.w4 247355621329797842 346991221929486814 112248478867199454 312123663670904646))))))))
def a11 : List (Nat × Nat) := [(953,112159447851086),(1694,10345088651613893591268673388552349),(1177,495208055827427600385702223889),(252,72540161371856267311964177),(223,2535581007247682047344015468617775),(2247,39050494449089252438382343620675059728),(1620,38884361232025742196235602044096954384),(1178,1135002772870799438),(2029,1058441579205501006),(461,1085463176969723982),(1788,594271670461197567123696238639),(2625,869290394855940174),(2217,6224305277483256729945177952398884736673682987076228393224919899799551718030017887219838745075863089267044568398700307332009828062322716)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 86484545993122469 47361491324699878 44263295226292454 76775132534876322) (.w4 8949395591858634 13734302559306966 132655964182488038 111817916751489286)) (.seq (.w4 160520350652374750 386406811083280102 410042805421583074 369510323724165046) (.w4 165862606863273726 160516279039501286 208753942663073510 58060718827180606))) (.seq (.seq (.w4 55804796037306522 44687333021648762 44405179737638130 221638147666150634) (.w4 305471695766756953 8804432041934850 327429303667985430 135043575220086014)) (.seq (.w4 44826262384872566 336012112847112874 411736006973262954 90710227140678438) (.w4 30903047798457606 169522400124800778 195179499892842914 242147191986528537)))) (.seq (.seq (.seq (.w4 71186965272122 8796945813544410 37929696139218038 258089406295769770) (.w4 271554244384981213 273391668975211614 39765730248819618 268878973675307918)) (.seq (.w4 37929696139218038 268926192899130026 237355795235014905 178527473372043894) (.w4 118160543987343682 55242786587082998 258045721859135402 321375212175431082))) (.seq (.seq (.w4 112526384492258586 131241120324719398 67775329366647918 109145317597841530) (.w4 50456865685056794 44687208467596850 60025936843179250 45249870653621478)) (.seq (.w4 161077382215697666 135324157056058690 302941539085652690 406776755617213154) (.seq (.w4 25688510908407718 310549536858119634 65514643047778190 368392940741003946) (.w4 161084180848247038 112802473495955986 135319737210178114 366418192165831302)))))) (.seq (.seq (.seq (.seq (.w4 44263295226286662 44544778813641322 335170376903239842 169522400124805538) (.w4 291964692625730274 16397135041731686 25966068749239078 226236034696544990)) (.seq (.w4 109427316645760618 67912459040006990 268601617923771614 266771914254123654) (.w4 63272683144023142 44126225668704834 44687333037114594 45249329511990514))) (.seq (.seq (.w4 368392940741002498 365989189276600602 43148437612335722 169522434647199418) (.w4 394426056157893074 78887323506944738 135190699498870038 201468920877490678)) (.seq (.w4 92677713034421502 8939761888463902 112523034331786522 45249870762681454) (.w4 216106418446206210 75229249395039966 411738691287450870 169522434647199418)))) (.seq (.seq (.seq (.w4 386263281833284050 220334650842589191 345310631155664330 44685855610308802) (.w4 52286203929756914 44405179544053990 161084069299684586 365989215047191058)) (.seq (.w4 59744963324127970 226239294352985666 44123111937344218 336012069864146146) (.w4 90710227140678442 135319737193268486 129832405451735686 135048501484521498))) (.seq (.seq (.w4 111826163086469126 44544778786641918 278031866867558562 109154487300857298) (.w4 169522400124808474 62323559974904226 218809495657745 62277126747914242)) (.seq (.w4 22740106053887894 216105847318184534 268605981539634282 90706670643775578) (.seq (.w4 411738691287975174 8941892231959010 335170376565075226 134198093714886406) (.w4 268644468803314082 224838331902790177 112803173825186398 224875109616388674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 25688717044032305 128433066623309102 204287935565597778 356280488740331810) (.w4 367824287152671714 164595312336513198 91693752932043894 96617645154700062)) (.seq (.w4 81980929185352414 160944487037994222 165871694997688802 23436921462391038) (.w4 132657480448151306 134198093839148342 386406562184630994 334182323775113915))) (.seq (.seq (.w4 135039696985329298 44544778809837382 43141102183327906 268601630453993222) (.w4 302947672273005850 96621459169022418 175573977856584418 219762376308754606)) (.seq (.w4 350508636746883282 409618532302135054 111819201152748766 23435740565152878) (.w4 43144237252158430 135329323641798910 406242091166927990 44686207755686610)))) (.seq (.seq (.seq (.w4 45107745934345458 161078953934399650 109998912201491778 335213305082745450) (.w4 367828002422071033 54540799760869550 81980946365746066 109012353834878190)) (.seq (.w4 775200063597282 33566777908207614 123928844042179454 72978592143707754) (.w4 365710368656261766 367825910675871742 8940955988073334 132648542460906670))) (.seq (.seq (.w4 287326171813187326 338554922750649558 406242091166927990 101544393560360774) (.w4 90989425520608502 45249870653621478 47363080523154690 81984760404584678)) (.seq (.w4 165870299130430702 88174379445718182 386398869914330422 111687533545106146) (.seq (.w4 366414099047714558 112807868160218686 65518474399650374 44405179436041462) (.w4 47363063582622954 76776395235594858 404315407593973046 386958890469627305)))))) (.seq (.seq (.seq (.seq (.w4 114208744552606126 287462571414195858 135047968864019142 65525698354154614) (.w4 44685962970990130 411728967541523698 135470061112726122 111826188882224534)) (.seq (.w4 172483037054443230 134198111113389166 365989215047191058 339153954756701130) (.w4 19078131098001905 118149974038609946 109284431435730142 299566833134145282))) (.seq (.seq (.w4 67775084354670018 101543800863927578 44123034444432630 161077382215697634) (.w4 76775132583232834 278039473484925386 135470181304970466 169522400124806550)) (.seq (.w4 386406562184634786 25825898220001739 14155625944648990 131241489889041538) (.w4 67911492760569642 375420787240272854 132645355527153550 112529970703047114)))) (.seq (.seq (.seq (.w4 404276920314170474 88182368124601198 335169805380683910 160516021103432298) (.w4 90717876273352422 45249101865485994 43981841689674982 302940869262116082)) (.seq (.w4 386259210457648158 321914386608630502 311529364771374598 134240171711334978) (.w4 78217943002465 4586396133425326 294259301209812406 266627955623275681))) (.seq (.seq (.w4 132646399203934830 65234327862585574 368101694710678766 294215724556561202) (.w4 135328602089523798 92396680162910626 8383370445265414 394420253910445494)) (.seq (.w4 123896048995478242 260305484667355518 174593214568661866 111402576437515498) (.seq (.w4 267897019768573698 50316355846870962 45257580422695814 54255648274580734) (.w4 65374567004574138 230078235017551482 0 0))))))))
def a12 : List (Nat × Nat) := [(1574,190835396216264655284349761203628886085173640000798858),(232,5152048990365477515198692019396634),(518,23295291831633537259775871037977513736764621201546),(1597,3310569047185766874235002229205103690328833184422671130752),(2613,23295414507513690168588361112618899042637895008394),(2925,9261817934),(953,42373970161023948254274528359140950155),(2090,4097356258801292866551361625776157),(2764,5172638441742746894210535885496349),(1634,32751341909301304041122673148017611571030247642733759777154736225382562297459799021139978085127041703095617183361660141867934638832663912477)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 132647391383591305 190069515259547282 389070094550510902 8384684575498806) (.w4 406242090989333726 302941573445782522 411730041241144454 114072907818404418)) (.seq (.w4 389115763122842570 3599524045333537 108868618418192430 8796159935320934) (.w4 48766955014783654 44124602145246866 65242144636601582 76356519210198570))) (.seq (.seq (.w4 211602106213010462 63688736746185366 234401106885282090 302941564792671258) (.w4 386265828991242962 265934129433847179 193163407542914158 43139366851390902)) (.seq (.w4 302942617098977878 368346401872358114 91562004790577434 113797492907246822) (.w4 289150918901302374 28078106063995914 407364662307397698 21052798186095322)))) (.seq (.seq (.seq (.w4 63687156187204602 93100668576532778 85084064554484938 8943983904361694) (.w4 135322520668409530 386406562099434194 44123192513637322 99574090489071410)) (.seq (.w4 115899420022738578 338125863801921474 406242091010558550 411730041241150102) (.w4 323356253151758914 386265828906046162 161783881761401802 173890540987689330))) (.seq (.seq (.w4 50316123888748086 44404041270101274 307302300897183562 111255314628413042) (.w4 109004004667362298 118125687418727142 236521132544824562 44122574911243830)) (.seq (.w4 234407793826662218 169527549764632830 411729152194325786 236556570558933730) (.seq (.w4 249037951384103249 232009874990762162 236518366580384842 247630988773232194) (.w4 70680153359058 13725910461385486 132645355758748306 42855649791388350)))))) (.seq (.seq (.seq (.seq (.w4 406250633889647762 169528172537387526 411729465761276322 389116007936109282) (.w4 111816078414914153 282681057214538322 30904443721288822 135460577844863918)) (.seq (.w4 406248005212644326 250588639897693130 27515049037730146 40463275861278726) (.w4 334041586447879310 82545979437158034 30899032048086454 135323229258984730))) (.seq (.seq (.w4 394419862972207826 174560595615492838 71225619980314 30904443902960686) (.w4 222832574876429594 225260454280499810 325877918537296606 231168581075142802)) (.seq (.w4 108167937554319730 111686121309020862 51581997072978442 95914013570566226) (.w4 50316123917060638 44685524837664106 65515304473003238 76356519466436414)))) (.seq (.seq (.seq (.w4 311525722668599198 411730041241145926 24422084140014086 404140095536566026) (.w4 302941565068321714 386406811285131986 375277421388539839 115897323887336450)) (.seq (.w4 132645355771733034 406242091010566078 112810964822470070 169522434461213614) (.w4 394428684852339106 246373576207215334 108156766243979590 110840321977681042))) (.seq (.seq (.w4 307162976697779326 186408510917381282 44967042797472538 307308683218715878) (.w4 160936610097858162 63687156050371222 234401106885282090 406239505613783918)) (.seq (.w4 135460895845854430 113224393969052466 302947311498241982 394428599013413586) (.seq (.w4 251433027189907999 8945134842619950 71457804586682 357969256965413914) (.w4 135460775586628278 411739919711677234 302942617274093318 230715802664643302))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4574623733327950 411730853212783270 358013023028052206 316037448369243965) (.w4 386406562107426970 17240838407104907 411027960057889794 109424047897911486)) (.seq (.w4 190912372316120262 311527346214472822 92684881125125558 386406561975179782) (.w4 222304875785989066 44122557745531558 222334962880153410 302945774060113513))) (.seq (.seq (.w4 105344103934137042 414657204561447034 404947984335962490 234407531880842866) (.w4 20027856996602578 307300308006797886 17240829817454842 15138280228062210)) (.seq (.w4 129834252473926238 361910233278649650 109850486698613994 76356871529891626) (.w4 131238436221693150 86767618747607434 105352577842874630 406242185477687198)))) (.seq (.seq (.seq (.w4 135331660270604766 389080153471394790 169525458078339554 273007580042832614) (.w4 353190461644017257 402024042199191106 131238491838285578 297318868420329846)) (.seq (.w4 372465892926890646 333618922676751530 85086229196114250 132653812403865506) (.w4 323356777021120078 161085928946082210 386266073594927622 18229109622287078))) (.seq (.seq (.w4 123925184829787714 411737029318607578 302941491699845706 169525458071268634) (.w4 394428599013410722 223141222792337667 404134572010832470 333619597025552182)) (.seq (.w4 85077910120242694 8937537299090654 109145347710193338 411737029243645210) (.seq (.w4 92687509820215046 169525458274160382 273007335237298914 58485405189745909) (.w4 363035888228178334 4574623733591450 411730853307023598 132646008466119174)))))) (.seq (.seq (.seq (.seq (.w4 23860177846469834 294881149483035930 361910233202238662 109007616593566954) (.w4 86767618747597662 222298867956122278 135180451710314098 114209788247609018)) (.seq (.w4 112242268070813262 411737029243514138 372471008150621958 169525458142047026) (.w4 273007580042832614 95071353895463301 191195350453390462 30751285265376386))) (.seq (.seq (.w4 257202538132081770 107876120222835338 8377336076643766 323345687647300890) (.w4 386406811207537362 13445912931762531 246366855335841218 311391191425941526)) (.seq (.w4 6131472071459442 354030952322760706 115904475218775034 406239015793656818) (.seq (.w4 357969806747829082 302942617274090690 394428599013420470 180085799298171235) (.w4 12596832145186354 263962095089942734 35537524010716154 30200588683119762))))) (.seq (.seq (.seq (.w4 157705600777137374 272022172818805126 238342258728052109 262692185030336038) (.w4 311522651677065986 302942617274096134 411729457444618478 7294957222439650)) (.seq (.w4 113789581696116565 201609662562634866 135183161711730746 190071877403874734) (.w4 32018867412085246 7247982799290542 128428840197357950 157838152153236082))) (.seq (.seq (.w4 109145347467579778 389080153479384058 406239015751979490 75648764429534042) (.w4 161641955476704394 35539753098746814 404138622183869586 135328962995225794)) (.seq (.w4 394421984622223778 383545221678443238 113787623075941266 30756984828404866) (.seq (.w4 29351615520640106 406242090989323018 234403198534355962 238304649099416274) (.w4 74812061940253926 357276466 0 0))))))))
def a13 : List (Nat × Nat) := [(2735,5172596342714467908996030167867408),(2284,76776087605357691703771165),(2764,9298217469024886595662),(2543,38690238350578609746731037),(2658,348491517859463771706522543993021820960907),(1579,15828459469254258434224),(2571,346652530329003456246103375889),(1850,4888640130871850261227064305238032),(1939,77078319060261350004236366),(88,71118870412924163588351098837436842046),(208,46953583770978025162263528152960453551624708276253),(2725,12203146985698195160202359187642275017826224217613589320912155123695837242)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73255974012005013 63404328295798118 249884352005212314 16503707473750754) (.w4 156852414201398006 167696811387851126 257624785092288642 15552319270880066)) (.seq (.w4 128423630532444162 12456004427253794 178528950840527910 161085929206651838) (.w4 35539752779061766 30200588683119762 75648764753938186 42866898536173202))) (.seq (.seq (.w4 169522434636193358 386265828991246754 74950188247581027 131238088056702182) (.w4 234410852159006654 272961666845058022 386263281866182406 156298194608827338)) (.seq (.w4 200204826383949030 112519624191312782 87901782448605494 159818810579553386) (.w4 112244956736328142 42864072264322042 58064163339831194 302940899019132126)))) (.seq (.seq (.seq (.w4 76355260939185590 386266073815384742 44405148559715046 159668564142658382) (.w4 44967171913876866 311527342066050746 76353413948705882 161641955476702834)) (.seq (.w4 279621997189999330 44122905840002225 60343038581736694 44971075844385013) (.w4 311532143867928330 58056544067848090 386258969712202234 213684406205098726))) (.seq (.seq (.w4 107884654643188154 58056544067848090 387954136443628258 46093071552939394) (.w4 55944863207589126 311527346263630362 58056544030100570 386263750010802682)) (.seq (.w4 101403057988807398 160093769991137590 161923430599034142 58056544067854998) (.seq (.w4 81391167143619298 300687355577566470 8666748044648986 223141257333510590) (.w4 161077347893453654 109003274336412310 35539752769357490 234400617157692562)))))) (.seq (.seq (.seq (.seq (.w4 386406562200752850 55952524617296842 65655384831894706 249883414601107262) (.w4 60307420658476082 411727902359225970 35539753077643782 323348509361638546)) (.seq (.w4 394428598811435426 31465684470890851 107883589163231146 23151589604797878) (.w4 169528172424146202 272163155112829346 301953069430808873 107878615868055486))) (.seq (.seq (.w4 23151589888568758 302940899019140378 285955428971643270 78322523592792585) (.w4 17381631836098114 411732695753756098 118124841310161994 162204888116438714)) (.seq (.w4 242703776620810746 411729457284588182 302942617349326958 386406811285129106) (.w4 49189098967565183 31465383590298910 285911585918355346 272119938862745070)))) (.seq (.seq (.seq (.w4 8937537356377310 35539752726892218 411739919860829330 372471008150621958) (.w4 169525458142047026 251541407593212642 321801083962859798 128423609068099986)) (.seq (.w4 123919360822150250 8796159931261862 109147400599182570 389081351775259642) (.w4 323345124972495726 321527125217455386 135039714091797066 272964492697207862))) (.seq (.seq (.w4 394428603230655186 53560605664717538 161358582281479450 333619562660434422) (.w4 110836598263711562 411739919708261494 321527125508690402 68616678927572558)) (.seq (.w4 386259210361442046 108167936557558730 44123798952420754 53419521240671498) (.seq (.w4 92677730056343186 161086452947422974 389081351703437974 169526635112508638) (.w4 394428603308253602 111816843053012275 316596885213745506 112248976948924762))))))) (.seq (.seq (.seq (.seq (.seq (.w4 40884246835301370 40463288475648926 24427761819911222 169522438658794470) (.w4 160373720581218722 307135215164534198 50324499068290606 76354998954951950)) (.seq (.w4 265476935783614066 123919768968964154 8658961438943094 64531490781734758) (.w4 234407793915926726 115899411233320374 212113507812338 34833685899314314))) (.seq (.seq (.w4 30901746404107182 406248005212638986 33049917583862730 156573868174545961) (.w4 156298642588770386 161645864042434382 27515396627434634 37929987952934918)) (.seq (.w4 24427761816243194 60310147698732314 35539752769357086 323348509285223570) (.w4 272970170894321786 169525458354381218 33049913296498102 61723574258702517)))) (.seq (.seq (.seq (.w4 98448516703135514 50597611792698354 44967008402876090 55944863217552834) (.w4 161646924802490750 178528950840791554 33006946135384854 115899411216270622)) (.seq (.w4 76355913661350898 160945715461950554 372471631003198102 321381208077445938) (.w4 321527125272366858 386263281866186318 260270675211791306 200210530049003906))) (.seq (.seq (.w4 135046444166486614 321374997623016566 406242091185668350 169527549749038858) (.w4 267479423344421834 180366818767340630 272121541117549546 237216491956535686)) (.seq (.w4 28078106065186134 70418139644638 132645355806204970 30901686274566962) (.seq (.w4 323352709711602610 234407794144250910 302942617098988982 202142549173021642) (.w4 95781337875547862 103795252765329218 370641867338222478 105353076336961786)))))) (.seq (.seq (.seq (.seq (.w4 112242268070808166 160945715459072418 63125937033781910 386256418413686198) (.w4 384400332494809830 8374535918912458 42867130509369762 40752111412292554)) (.seq (.w4 272679603109567646 113083136802624762 172202227765682890 362901619160058798) (.w4 291822504311858366 128431485891838558 209632270917375330 406239612975390774))) (.seq (.seq (.w4 110832080003600862 189367240637098330 55944730311854202 85922717052372930) (.w4 335026963369102114 362621449920256162 411729448758480646 161082385574856874)) (.seq (.w4 386266073594927622 58064806503099110 8799152435997410 189367232265260254) (.seq (.w4 370644508788983930 234407793915931930 302942617098988982 386406562071521346) (.w4 265227537503857610 307723714583396354 128423630320249906 209632270749866738))))) (.seq (.seq (.seq (.w4 27945786777477174 109145347563921622 362611446637726810 44412322030356582) (.w4 220756416467773018 63122831647510162 411734675741679182 404128619461148910)) (.seq (.w4 394426056190791430 66892899445451494 47650968045946578 63124120334437382) (.w4 386256087684941702 108446705897810662 123928264165368570 8805488312915910))) (.seq (.seq (.w4 44414825999047410 170223570618361434 162210179794142462 316032766924362234) (.w4 406241820424079462 234407793915924958 78041005703235330 135327425480426690)) (.seq (.w4 386406562099434194 272827366170012618 118153083608695294 210619529042922606) (.seq (.w4 85220331043761374 27945786777479462 115907013376540922 172055022016734142) (.w4 328131492265398794 195565982455638190 309037386 0))))))))
def a14 : List (Nat × Nat) := [(520,320290918223799900928970547350410653516446372857995322),(428,127248076514007505150648459),(1518,347124572451314225268261509143555120128016),(2261,582633201811026652007249828310981660467216),(327,129665928153236763500060811),(1933,52592885348214885929459771),(2525,34065382352654991381417306596601593995),(1939,1135017068937879630),(2576,77076400567353036575088718),(2633,4612194978516829691933),(2466,38884543781143745265288284676734197899),(2828,90391722962187708424192697894136062091),(712,129364471673259983777833038),(2357,1397194542181890433512771045315756578466562813464742128833547766007245206018190211457248067265377453008715293010124193823)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 337279862676726997 67063910808750982 65796122319717638 42857625429149506) (.w4 112240528860449938 135326248471702810 63124120326443730 386262366943391158)) (.seq (.w4 401747424053406666 93390557118663842 341650266799539530 337280094603385574) (.w4 44967008424102402 65656046256325862 75656044656133950 30196345369856150))) (.seq (.seq (.w4 161086453222146286 272962427075371670 135330161163051950 169525458078343586) (.w4 401782137082424034 386256886801180893 87892196017876127 311534695061464346)) (.seq (.w4 386264329773451850 272687199858830054 24277339164574734 192605452709596778) (.w4 109989678001359918 8798564838475522 44404213363051742 92685143063209390)))) (.seq (.seq (.seq (.w4 135190755206704566 386266073719182034 108446705561086694 161780210594940522) (.w4 366699873243170810 324894529929544718 232719450812519010 53417107633939950)) (.seq (.w4 55944459542005910 95914885468194234 60730277147642398 44404024089969918) (.w4 339390443947231050 92687896137242470 160945715459066998 109993500707852770))) (.seq (.seq (.w4 67768496198190850 362614272952835662 386263281866182406 186665355356482278) (.w4 71423193717590 32025924336025930 27944743031996438 30904443721288822)) (.seq (.w4 404135851835850990 394426056411255506 175018638740400870 115898775857341042) (.seq (.w4 220750197347130978 234407793915925766 67777665628703798 401739281830714958) (.w4 404135851929962598 362614272779562266 386406562099434194 111399049072061386)))))) (.seq (.seq (.seq (.seq (.w4 112809272716760930 222446782598550026 90152654263224650 44967008423971094) (.w4 65233829516215526 30196345369860226 107878710437150958 234403202595761590)) (.seq (.w4 406239703137191814 135330161163051950 394428598935687890 29773798008331691) (.w4 112239304644035166 108446705760316854 55945632236639586 53420101042374078))) (.seq (.seq (.w4 128430601140766870 27945786794910458 162210548974289146 189369061703225850) (.w4 311527346214481178 67777665628707334 362614272952835662 302949703794757382)) (.seq (.w4 267192451763868370 221919871769979618 156578223477038873 380062426996212550) (.w4 40463275861278726 321236725570407566 112803916791747434 30900209073196026)))) (.seq (.seq (.seq (.w4 81840264919196590 65233172639058302 110837925731309730 135460564959953974) (.w4 406248005212645442 245844999977118666 334183848356684889 112241529479046322)) (.seq (.w4 267201188004170782 337280442478953726 411734293260207334 100041206652279302) (.w4 181067710328675901 24277339386485966 192603215025868062 85220331283486562))) (.seq (.seq (.w4 307866556564705890 309421381873632026 53416665132633310 131244809691802038) (.w4 80997029524081434 67063700355360114 65796122319717638 267196892719286082)) (.seq (.w4 135469640473972478 109145347519096898 234407793915931930 63130008602349318) (.seq (.w4 386266073820503630 158833385280744166 22741532207426222 406239033251537314) (.w4 384471670480897226 321940417266520729 411730964685851250 43148437612337670))))))) (.seq (.seq (.seq (.seq (.seq (.w4 384428454572786286 135330161160432862 394425141487014610 254810335052016354) (.w4 345450200464034922 67204205872874742 310969215185393914 63124120262615702)) (.seq (.w4 252131878296169910 384428454877921534 135330161160432862 272962435563983570) (.w4 158869232181127906 129830339474432873 67349405980099694 328839427268480162))) (.seq (.seq (.w4 406242090989331998 30189507762131422 93672165237654126 68056799831329686) (.w4 131240107014031106 135330161160432302 234403202700091810 206016286485189330)) (.seq (.w4 322648081546019729 312517495182527602 157701172699794538 294919532198302114) (.w4 252131878296161398 372465244381708542 104359847730940518 96902672336227906)))) (.seq (.seq (.seq (.w4 63122840456070398 384428454572797366 135330161160432862 161083880414585250) (.w4 386266073594927622 336997262423001795 244815818375111502 78614452232069782)) (.seq (.w4 132657416131514002 321946249655953474 68051749126212170 386406811285134926) (.w4 90149755383352003 96899751491078002 131240106848883170 362614187130563246))) (.seq (.seq (.w4 272969603740143366 96944982110315454 61433440817317517 232437666757543630) (.w4 50182026522596310 51722644081149758 66922047996110150 47649864298603122)) (.seq (.w4 96905889066190730 109145347529188286 234407793915924958 411735852331371574) (.seq (.w4 384428454877921534 135330161160432862 394428598935687890 4724632902937318) (.w4 30901737813255126 21892374172995338 8949395539045598 362614186794364186)))))) (.seq (.seq (.seq (.seq (.w4 394426056190791430 78886568790107071 226241334480277250 22741647821439710) (.w4 244816866154450498 68057693480228414 411735852331377302 132646399560712446)) (.seq (.w4 114076979355134018 234401106606887494 386406811285131986 331367771459594355) (.w4 353324430512293750 110693816431087362 25691964146914606 22741647821439710))) (.seq (.seq (.w4 232431967195438138 266349233681277218 63130270587496562 43148437612342710) (.w4 302941573633609402 234401106606891966 386262366967894738 238737083579182026)) (.seq (.w4 118151460139632042 329262258183540290 110693816602005098 71156894603986) (.w4 131238350010133922 71716992574884622 69456168930191582 65233825201063158)))) (.seq (.seq (.seq (.w4 82545356654061682 234410851935915142 43148437612338766 169522434672758458) (.w4 394428598953386402 78885408964250179 226247781226185958 63124120334435034)) (.seq (.w4 372463079348186550 21047407927167554 132657480219168518 68051749190051906) (.w4 394428598907767398 227513369541978854 78886770380442538 129835450646990594))) (.seq (.seq (.w4 16402795930527498 154323378323402146 25975689475850246 234403202829320926) (.w4 92395477521075254 406239453900898902 272962435619557050 394426056190791234)) (.seq (.w4 93664579160746722 109427316369201874 311524507300207406 411735852331375110) (.seq (.w4 21050079286984958 132657480219168518 386259210361448514 129801998402136806) (.w4 238627315769484878 109998912090342110 238666962549670142 0))))))))
def a15 : List (Nat × Nat) := [(2855,49145825092936497650647428636450249071514824573067),(304,413104584574102042851805408875383818163877454634262667),(1779,1427420576919835331646616405228120970220535836),(2576,1135017070212948046),(2731,4612122910476558884893),(2287,1135017067729920078),(656,9408974513904007520334),(1594,8681502735954169514714257846550587),(1695,525586989802482558891140528749309667875497261962449754547682070572806869300040813506478727184)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 234403202531924605 406239453900898902 115899394320043706 109713202419933602) (.w4 238667632884263650 226238890844294761 167693427070665434 411031537912585170)) (.seq (.w4 238620413679174438 8945160702078390 161076875415585994 22733234000042502) (.w4 302948509791628570 238667632884126418 67345652194288749 69737557972944126))) (.seq (.seq (.w4 90152373999086306 317865322133914854 128425086589147774 266349233681275342) (.w4 234407793915926762 132657647955937026 169522309867055170 386406811285135778)) (.seq (.w4 128433070846941419 321938931195781882 266349233682976402 362614186963176010) (.w4 161082385597800866 386266601875905030 330496920971979494 238340283045192386)))) (.seq (.seq (.seq (.w4 115899394026710218 224410866628763026 63127917085527034 362614187137637966) (.w4 92403986000847266 224452901754710754 44124739549340661 75937433732455826)) (.seq (.w4 234405135254357486 132657647955937026 321942178183063618 86877064453761762) (.w4 222300830810049374 219905862708823950 328132866533819890 87048887788446898))) (.seq (.seq (.w4 224407915941005170 63127916945410626 362614187137637966 386263861686772130) (.w4 633556080634826 183451404156474654 273392232816385026 241858282227965210)) (.seq (.w4 30900277537866634 21051947581377530 23442590779114382 135320411469451018) (.seq (.w4 132654907598644218 411736767258503234 406242090989329998 36808214754733002) (.w4 273383479714717062 36381854424961714 298860826083787582 21041412259128230)))))) (.seq (.seq (.seq (.seq (.w4 324049009984340634 43145865004650250 272971424771932414 109151167241195270) (.w4 411730814433832218 396109781049519050 76497883867057374 234407793866383778)) (.seq (.w4 386258166785708754 128394833971981030 244816986334102026 68759967714716846) (.w4 44130924337112954 286059031920845726 107878740500220830 234402416553304726))) (.seq (.seq (.w4 156992924109832786 231306110444178538 406242091268244134 386263281866190046) (.w4 395932933857422282 132648276208852370 404127953746336174 302942617274090150)) (.seq (.w4 128390968501415194 13306674234332342 111393728662929986 3589018642874578) (.w4 74331006766222 267755444693836602 108297564136875742 8377361729784950)))) (.seq (.seq (.seq (.w4 406242765198918310 343752670475529438 101688846448792294 85923438625492134) (.w4 311527342064076030 411731651865811462 169527549764634526 170269213543574242)) (.seq (.w4 291685542107613845 45815247330543986 44685499072055978 101688846449714354) (.w4 68619174277350654 113939562040593554 104922132101925454 135324268623892154))) (.seq (.seq (.w4 170269213543574242 113788632679262037 363044074542927466 109151167241192026) (.w4 372474160359735534 76495998427533794 386266073563073446 104222640721405783)) (.seq (.w4 343339138075527822 118122839601910238 17805077023359802 135182319834563514) (.seq (.w4 185001801518090206 213996288404952918 101544999195843190 330531373800162534) (.w4 109145347775734914 311527341966699802 63695080260569678 76497978339175862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 132647172402514854 323348161227590694 386259210361442046 260262141111774154) (.w4 75138335184394 314343015235916146 111396885381064862 81558729821064078)) (.seq (.w4 101967400703036542 111821945396996306 109145347557888522 114070566949036694) (.w4 406251093144052710 411729466003100094 104922132101927394 302941491755290374))) (.seq (.seq (.w4 386406562184630994 97893671397788711 307442390039857562 307488015285822642) (.w4 172334409644582813 162487441455385406 135181297539031586 128429411414508750)) (.seq (.w4 115899411222308694 104924992457615938 109145347579512958 92819850636495866) (.w4 4583836081131270 159810770625834266 131240901258848602 234403202829328802)))) (.seq (.seq (.seq (.w4 394428603308249810 135040216662708967 381057609654799418 38493049827037798) (.w4 156996080829015218 111253622673057870 109847553282872038 131238435892562846)) (.seq (.w4 234407793867558006 404127953664028086 394429208821043922 291646454986124002) (.w4 231031850973990022 115897397197082366 249886469425796078 211602144593906598))) (.seq (.seq (.w4 323351532850848406 302942617349325038 76081177441938714 386258166499707642) (.w4 115869764444039910 109151167403067298 386406561975184666 69175441548153839)) (.seq (.w4 128425348399437470 21607166672962070 8385307533705938 98880650555493454) (.seq (.w4 406239466775187206 302941491732095974 98915057846784722 78332020867148345) (.w4 135182319776893850 185573113848468762 27101804140757918 70383777153382)))))) (.seq (.seq (.seq (.seq (.w4 25826130149188230 179514787458910970 123926984334836370 179371902548903590) (.w4 8377073924376690 406242090989333726 135321927968039574 302942617274096134)) (.seq (.w4 104685543969991394 260720404481383541 169528172794813890 394428602989093282) (.w4 301961766998154483 345732873869133030 111683153542189762 343340366737249046))) (.seq (.seq (.w4 161078966819425398 123929226270674086 135050017623572734 82545979489984930) (.w4 98591784099327414 369131284589514502 81981092394379749 162483064882539714)) (.seq (.w4 311527453515655418 110131214632557062 169528172534895598 369131039783985570) (.seq (.w4 190493080355279769 287324724381558394 55805513029453482 328843228314535142) (.w4 76775626436448738 386266073492818378 309412873850627707 101121257666447686))))) (.seq (.seq (.seq (.w4 26073126544935754 326863591956481062 173180668560343574 346567699401999738) (.w4 115901442722310394 414686791166006254 231305422979665594 311534828063496390)) (.seq (.w4 302947311458659766 104641013460700186 386259210297609990 277574948130990822) (.w4 123928264285293578 57783783526434358 316179122306221310 311527342051755934))) (.seq (.seq (.w4 76775626436455862 169525458118052298 404878606631906018 351352851307367245) (.w4 115908714273377014 104932152168098370 411730814377599394 109005314500139526)) (.seq (.w4 394428599031890598 341361524715334899 179514203382030134 406242091166932930) (.seq (.w4 234402416553300450 386265828991242962 287317753843588919 101543663669026918) (.w4 330523355095696946 76775132578653314 2023 0))))))))
def a16 : List (Nat × Nat) := [(495,16049721311796185407627),(961,138551887667278),(1643,1059737127040475124492474499119),(2072,2854842514969544054672373202720063096320540830),(2184,105325098482647035573836118917084973461100872964494535675358412864),(1275,72845160126601357190242351),(2702,2854842515467558290554371565099802112720068766),(743,129364471439058507020378190),(2462,2843689417452319389882131708614189426203000971),(350,84576918425237315472460445164420300939),(1265,1059753750028767297207519526974),(2876,4772706599383788546043207153780875216659374127),(1997,4888640131476571425426670539513903),(505,347130055841352537462920242284264076558476)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 71189772355569637 30611398193517849 211125705315662 25966872189140994) (.w4 302945000929559262 394429208547241398 70723961662774727 291821602660747214)) (.seq (.w4 80010862073422942 402160484755113534 76775132534868786 386257049862080970) (.w4 10345345732217059 135178931247842002 348399434216835994 335737462551154242))) (.seq (.seq (.w4 109144093476850794 135321927690691222 161085422155926554 43558671413615110) (.w4 281131261323316990 159819772624441806 23860439706437394 104642328032652570)) (.seq (.w4 386259210361447398 176530241855236838 55804959277909374 83433934127696330) (.w4 56234962482831897 44968116504168774 394419914324642618 10345345732217683)))) (.seq (.seq (.seq (.w4 135178931247842002 20762698785037226 328836553985695174 68191094904521974) (.w4 43561789864216362 281127254258942342 159819772624437502 109850495245947342)) (.seq (.w4 406242765216879558 92819850729824918 76775626632143846 234402416564308426) (.w4 394428603308249810 380346264301907187 63407673888670354 104640665578974450))) (.seq (.seq (.w4 411739919708261494 169528172537387526 104685543969857954 108164767805538477) (.w4 317302110128118590 111960677302337666 311525761440227506 103795557968055466)) (.seq (.w4 8375884201265994 113094969598749918 411737815164463326 162488583700286030) (.seq (.w4 81844022920030382 394420004484744422 326414408520772322 311100220188984310) (.w4 132655942612485334 340939973723103410 368110083030322318 161079078491982578)))))) (.seq (.seq (.seq (.seq (.w4 323348509193866406 44131495572474134 234410851880077118 302942617349325038) (.w4 394428599013420314 98730550306579931 102819057450986210 76070268365510606)) (.seq (.w4 351355188025298578 302947530737912938 135321927962922014 337280047341831414) (.w4 234410851843376358 65655410654515922 132616438931598050 366413441831343490))) (.seq (.seq (.w4 214277849077065178 81848717292023066 104640313350622086 394426056190799070) (.w4 351361806353868251 63687718845615210 302949777000957706 234410852160965662)) (.seq (.w4 65233172450972370 104640326236310346 118124343101565666 328563570358561246) (.w4 8937537045466882 135040220786002842 379088770862485178 406242185479129842)))) (.seq (.seq (.seq (.w4 323347856422408670 65373918482735522 55945150970137278 101685178508971034) (.w4 82968148913227006 45249656181819850 135321927874709326 104640313350628722)) (.seq (.w4 394421984622226870 135151942802549474 104501190829872526 291823230215851182) (.w4 351353792004826206 330525403803880182 88174568441585638 101685389012306054))) (.seq (.seq (.w4 45249759257626166 65656046256063742 211608058756794174 92819850729824918) (.w4 386259210297609990 115865332030319562 402306586829725714 132656264873581982)) (.seq (.w4 104363601495001370 65234314827597330 44124009445786878 98597844164879714) (.seq (.w4 164595935124720242 107887682349113762 234402416553300450 411730715550487250) (.w4 123886982326987490 320818477061707198 135045748343114974 156996630441170394))))))) (.seq (.seq (.seq (.seq (.seq (.w4 364589304794129314 161085422061423610 63127302821187258 104650887645048030) (.w4 406242091204551074 104218165373506014 169525458298275062 386265828991240758)) (.seq (.w4 115899398525330563 132654590002795650 63123570488055954 234410851908660446) (.w4 394421984686050206 328808371751955170 131248834108260998 214279579980604898))) (.seq (.seq (.w4 109151167513037366 135324268560067866 386266601815475970 220053148786207690) (.w4 65244098762843678 160940071868106922 65239279069276898 368107029060062430)) (.seq (.w4 82545408197864682 76784572890417742 234402416564308534 112250544488132022) (.w4 394428598811435426 68054703953325291 76784572890417034 234402416564308534)))) (.seq (.seq (.seq (.w4 112250544488132022 386266073594929570 53557325565958943 330523797488346222) (.w4 44404049880615426 65233820926149862 8949176621532978 91974291919408826)) (.seq (.w4 302940869018715906 311527346442931230 234402416553307574 394428603308249810) (.w4 408078284120427423 396392468154747906 107878615693729494 406241953571996342))) (.seq (.seq (.w4 82545979618831582 386259210297617846 186836537656454090 492931261072134) (.w4 198932665283182598 2192609010060310 311525722668600542 323345125056649734)) (.seq (.w4 302942617070407434 386406810970696986 331089814065545427 135188955486824758) (.seq (.w4 129832117676746566 317154393247516818 210337113577425558 112241602328464330) (.w4 30899032048471206 76503222441676554 164597666201800378 91129995847206674)))))) (.seq (.seq (.seq (.seq (.w4 135322120961329830 94517260436179974 110839810943811794 366415009576854566) (.w4 91411891437374282 54397158885493014 44404041270101286 65374562709472486)) (.seq (.w4 63686232694523710 234410851935915142 135469700252110598 132657416151829406) (.w4 394428598811435426 396529117217064887 108308507563852974 135463962371370422))) (.seq (.seq (.w4 302942617274092446 316452448749726666 34981651780017398 407933681183560066) (.w4 4584978628149310 109145274500583058 323345124701973942 302942617070407434)) (.seq (.w4 394428599031890158 288031568680232975 287744613306797822 250025106680253566) (.seq (.w4 346146406273590606 94796991604263590 45249759026678274 65796122319717622) (.w4 231304052890208070 112242195034744846 411737029243636766 24425107623709262))))) (.seq (.seq (.seq (.w4 8377073991492582 406248005212646622 69500927075494626 289147766390204857) (.w4 112242268250901726 28078424077831198 135469773243876238 406239015846087582)) (.seq (.w4 386406811207544246 360784007081928719 113939329886913718 323347572930711302) (.w4 69501171803427538 380062869378374829 57776061252963614 123926649492018766))) (.seq (.seq (.w4 361908545201186986 115899922271502398 30901385705753718 48628244714556442) (.w4 65373918494525818 81850031586093286 111398745058247910 65796156716030450)) (.seq (.w4 135460577778145710 302947311750548382 411730041307859402 386256156515441158) (.seq (.w4 259979824321473482 40463078054895206 186414527931285506 113931117877200046) (.w4 186442930570070606 0 0 0))))))))
def a17 : List (Nat × Nat) := [(505,5172640917321258511726235977203852),(592,11115386922425895331821172567449739),(724,84576918425241547745927841932748398731),(2496,18743040535896803352769),(2857,347130055638493775176110256293450614030475),(743,140201155108942),(493,900815593455493198),(581,581892271876390438311077617742),(1324,8165750820970958120087483387073983663439033976780750498104109739083007649197196673055)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135469700252112049 112813494622030750 234410851859498770 386266073796907730) (.w4 196124744583124147 83675568724186290 44122574883588938 231304052890470222)) (.seq (.w4 411737029152934186 104642456799347382 88174379737620898 169525458118051766) (.w4 65841752378256098 250023560682740721 94796785227343182 44122557715646978))) (.seq (.seq (.w4 411729512961738014 323347572930714118 69456293690151634 394428598714830598) (.w4 327575032076339847 186548913105208886 135040981004264218 107887373396027438)) (.seq (.w4 109004017552265694 135321214702127238 94793757335165446 406241953571996342) (.w4 411736767258502118 316213988968049378 243831480306833245 8655357791372278)))) (.seq (.seq (.seq (.w4 296475165150223490 328132866550598782 50597891183024774 111395094316385518) (.w4 55522637848183982 227647008811058742 115905269561362034 160093770061783834)) (.seq (.w4 94793757288367882 161077386274342734 113939561968771734 135469700252107630) (.w4 406248005212638110 135321214691511322 65841752370654154 135322572211556093))) (.seq (.seq (.w4 65798823852319718 302942617070407434 160378946486250442 179513263003600658) (.w4 3601267908619654 8946771212435502 109003875589492410 311534828198758326)) (.seq (.w4 135463962536516102 386263281866181534 411842944420752330 73669806593246) (.seq (.w4 4586065309671226 131246184113048662 106195899113611478 109145347561425502) (.w4 8377073991484270 44405604657464574 46375835015259566 65233172639057418)))))) (.seq (.seq (.seq (.seq (.w4 308148023176140946 162493763683159174 311527453813705830 67769230637603334) (.w4 302940980891553466 394428603308249810 31739720477483631 135038906445662582)) (.seq (.w4 30895304038359662 8375806947430154 339389808310552454 337280223445721750) (.w4 132651836671722726 354032305527000838 169530638100925574 386263282091756538))) (.seq (.seq (.w4 371169406566607590 267334258707605994 135189844483186322 324895977332873954) (.w4 288867017265187918 111684661071250762 112813383000461834 107878615676031558)) (.seq (.w4 104642456526982310 67777498442563822 76500332147311854 337279050891594318) (.w4 132651836671722726 411737389996908962 394428598811433478 287740394846399206)))) (.seq (.seq (.seq (.w4 222159389056109662 402590149218084174 85360213791679858 44404024089970550) (.w4 67775458017478470 112242195176163454 92825880630469026 63125937033776902)) (.seq (.w4 386406562200757222 103937424032902090 131243345307305790 266358154328476254) (.w4 135328602068295950 402580880749437926 112810341931355914 169525458375477546))) (.seq (.seq (.w4 297777133187836642 91418441363300053 364448837910332938 92825880567417202) (.w4 47641712206874370 59006789734312674 188243488370132238 59189569480363102)) (.seq (.w4 44406085675451798 185292476270061786 85079933114977938 297733693584508234) (.seq (.w4 164595935124727630 160936610128399478 411734675741676002 8383748346941190) (.w4 23434086847425758 104642456876559538 394428598935687890 40755955139717862))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107878615927038886 8378010274311606 402580300592000222 169521498158345498) (.w4 287996540245844386 89308023243479246 161782667085547946 68052213085439806)) (.seq (.w4 184764925434991074 185291411154077501 266349233681270090 82554990300304514) (.w4 109151167241202866 234407793915931930 104642452586697426 386406811285136358))) (.seq (.seq (.w4 137852415121861811 14853940395976466 107875334219825270 257163025854966730) (.w4 129830781831947190 80714712728145182 131247386622499002 106195216207391698)) (.seq (.w4 85216817740057182 135472230069636318 80997751103097758 44405604681189754) (.w4 65514664571643310 111395725677366090 65233172639062186 92825880562571410)))) (.seq (.seq (.seq (.w4 67777665628707334 323349553066610362 164596622617544838 386406811285130374) (.w4 261990610740087327 34411405007986278 273253479445759042 109005314448362614)) (.seq (.w4 30903477292444850 302942617070407434 394428603331980570 369933541336721971) (.w4 118160630066259066 105909085657432310 77620047339523690 135039305973828694))) (.seq (.seq (.w4 58065679633293330 91130828731787282 164595935389092966 161078966818254106) (.w4 50315054495370406 81982058783246014 51581704990033134 55945150970137278)) (.seq (.w4 111395725677366090 65233172639062186 92825880562571410 67777665628707334) (.seq (.w4 323349553066610362 386258166777186438 85183073510173642 336012525282989770) (.w4 111395429325677678 95915349554829482 65233180955969914 132651836674090414)))))) (.seq (.seq (.seq (.seq (.w4 311527346346724470 411737389929663054 135331380889716870 386406561975179782) (.w4 79166865648233418 118159118159390450 93385583564494098 79456398996606402)) (.seq (.w4 44122557674620786 111395712811472466 68056361933283862 92825880588393874) (.w4 76774226293097326 110834167469771210 135322572185078890 71345852582938))) (.seq (.seq (.w4 135460547693585318 169523220615856382 411736767475551134 406242090989331430) (.w4 115944298232752866 231164724473433853 65233172639062186 115900626701194698)) (.seq (.w4 161075350657109070 402582911964088778 135469700331800322 135322571916118942) (.w4 302940869139571350 411732695849962526 311569651852323554 136595737679307345)))) (.seq (.seq (.seq (.w4 44404024428005758 112247791632582462 169671607239642142 406239015846351318) (.w4 357969828234069918 169527550017478662 386266073727177170 93109193911741763)) (.seq (.w4 386264475795005934 4715859440870907 282680679257410666 302940869048468150) (.w4 411730814433832218 311531233343377874 159256907636386762 282683690347989562))) (.seq (.seq (.w4 109145347789360806 288446664411786678 169530637730390678 394428599031898530) (.w4 358819321443167559 113083515019002550 99019133469794770 159390074012896362)) (.seq (.w4 85650605384737894 44404024132437226 240734297862113954 68621970368039038) (.seq (.w4 411730853035183250 288446664411910870 2190676362985710 311527329042599150) (.w4 407834093887237402 116472716651335453 407830859566624182 0))))))))
def a18 : List (Nat × Nat) := [(604,189339092582350625031271690818310304244355302248677392),(1312,2832539046016453140227311161403310334847058059),(2213,13422567502),(2430,77077913389532564195598490),(2008,9371508992729422356509),(2897,34231698133683926297249187126862798880)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 404127953742668437 394429208821043922 131950142352567623 411732695805009762) (.w4 394426318294553042 388086718753051059 304673265613085370 301256069291116641)) (.seq (.w4 159389232192361302 304630457849290594 311531233159484114 386256126676239666) (.w4 24140453319912394 246365133262630366 112106908067765678 58483098747473194))) (.seq (.seq (.w4 85784986181248102 50316643632482766 44415199594349814 343897101600098394) (.w4 75655146903509214 190070004873103514 136445916564365154 169804682563882102)) (.seq (.w4 68470216169299974 160523550285434654 112811900966347414 107880458488851738) (.w4 386406811207544246 245385492949740258 234679957376404590 136585756176489266)))) (.seq (.seq (.seq (.w4 311392926542924618 99010169572106822 65233829559077170 77481268362414654) (.w4 112241589438981966 406239015788678174 136165609868821810 302949777063219634)) (.seq (.w4 394426318175408850 131908576774138594 136457242290758422 288446389767836370) (.w4 174166054569574638 44686989439734226 386263544010181130 214980672438643658))) (.seq (.seq (.w4 104928153646465922 136593676110732650 411170239667968374 34411404710970394) (.w4 156288982969942190 267757789761704278 109142650220781722 406239015956846462)) (.seq (.w4 118576649065533214 97887821858145918 289007733103985894 331650650867434906) (.seq (.w4 77488234544964246 411728950323909042 169530638102367238 386265828991246754) (.w4 136313352394809499 234821442098630262 304348986937641106 214705503492577862)))))) (.seq (.seq (.seq (.seq (.w4 401315282633428646 234970056743652354 50456685326567370 44685499101023530) (.w4 90426587279459966 77481302670517090 46797304528178974 109145347835759622)) (.seq (.w4 311531233159490998 302942617349325038 407833844786736410 90848322994505825) (.w4 159668641500563634 62142939284318474 62701478444733434 44406055614744254))) (.seq (.seq (.w4 270430883087581914 305615010049101598 263956520235106678 297311970999870162) (.w4 112249071475950190 170367941980397986 23151572653642482 169522181310320334)) (.seq (.w4 394428598943683026 286061251570674406 411732695849962526 286095921577136594) (.w4 78771873849369 337844509443303866 160516278861892754 8383387735888618)))) (.seq (.seq (.seq (.w4 112811900966346690 302950008712146202 136281544971070410 249042590005666690) (.w4 44122574911245130 169530702207846218 394426318344753618 97190592771369698)) (.seq (.w4 136306647853369262 124487666439491190 110693962433762662 25407143283327590) (.w4 13733989174945282 310971951085464778 302940886160443966 406239466667581446))) (.seq (.seq (.w4 116461700024045350 169522181056176066 386266602008154578 301929568765422538) (.w4 17390797463687474 331088916527648210 342909160280754098 76080528893349662)) (.seq (.w4 75226328851752446 44686641609246534 111818694099412686 46807685477901522) (.seq (.w4 357969965868977390 109145798807326414 170367628447782782 8383387735888346) (.w4 406248005212646622 407833844779264970 131942742125783373 202453688434494114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 160523670501132894 404127953653014534 407799270214800082 331062185912773346) (.w4 220896728937334434 63126542466484882 386406561887750022 218074849524490655)) (.seq (.w4 216806773062438474 108020878046070638 54263327704424862 44406704178399382) (.w4 331651303744940478 61155955955143510 67485929981675190 339250204675474854))) (.seq (.seq (.w4 169804686802488438 302949776691240966 411729448578788634 160516278881552262) (.w4 386265829003698838 112953178550414282 94093011992124210 30759072098887126)) (.seq (.w4 31744663953411882 112238999784598330 407788798952018646 190070876779253414) (.w4 411730814381008718 311531233388331246 302942617349325658 172861742783998690)))) (.seq (.seq (.seq (.w4 244399395576681058 411729448504462574 370636202187622502 160516279039503582) (.w4 394428599033340566 159109415176799067 94929736148654618 44404049859250038)) (.seq (.w4 373879362036107778 77336171283948754 136174830903036006 169804686827915134) (.w4 411729448758488286 160516278881552262 394428599033340566 373876325749000063))) (.seq (.seq (.w4 106189362025662850 169804682563885754 240778445812860806 130256473239656805) (.w4 242989932992994146 111817848153645710 169811623433536750 307867054738967606)) (.seq (.w4 27939683860681962 342769707199041310 407788798926588030 404127953425739190) (.seq (.w4 112246949877195170 311527329042599590 354072124227529674 91277287166642729) (.w4 342347142395136626 92256866104444806 24006428814715618 3457390788939562)))))) (.seq (.seq (.seq (.seq (.w4 131952199423955382 8380338142121078 116467618282406682 63124833080124942) (.w4 311527328947580230 406251325169541686 394426056190799070 44967926740527842)) (.seq (.w4 173048555301575202 386257419141056258 242987247725161190 136596420533355186) (.w4 343895254978856174 108020882216779874 110841215364830006 112241589666654030))) (.seq (.seq (.w4 27938459662355486 240735629499370962 406248005431132398 133351104850627822) (.w4 411729582000113410 311527329042604038 246616669234998218 384143582351794830)) (.seq (.w4 23574175706196046 107878615694377090 130257860599024694 62705210528963322) (.w4 169809183879791854 136172915340674950 302949776691239610 76501285422443802)))) (.seq (.seq (.seq (.w4 67496070392909518 311527329153363382 386266073796907730 76494207427053695) (.w4 331650650867435610 133350829940478806 311527329268175570 50280528592842054)) (.seq (.w4 77445017045826 136175827499158766 8383387616751030 404128366059531546) (.w4 386256096510153426 279267753648663498 370783313408633558 175436398270418218))) (.seq (.seq (.w4 219157152727954 137857483222225282 54259818701333510 53130220821613674) (.w4 174164224582551650 307732871686850830 21892374231191206 170788272970862374)) (.seq (.w4 170508370005660114 404127953653014534 63133161232601810 67487021221489990) (.seq (.w4 388898069484219338 130253892001531634 124492468465240446 241579311216004170) (.w4 349522190353105626 170797507147661958 311531233168921042 236268232240988398))))))))
def a19 : List (Nat × Nat) := [(2164,76473450326598463089901707),(2032,436892049170882577),(2897,95667981393998),(2151,2660734062243532657252187950988585726251064049079810097291),(1710,9335137979321101443211),(479,85768417165376),(1211,138548934877262),(1678,435593334680508018464697711762062178738207)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 407799270214801977 236275095285206106 159528865872816349 68056958922984030) (.w4 342205524474277062 310966689746593258 311527328989776446 302942617349325038)) (.seq (.w4 411739966910049562 394428598812346238 288594084830159495 342909276353407210) (.w4 341501836974556810 81561401089000914 90856715326260454 331651303745063426))) (.seq (.seq (.w4 111258188187374422 8386325283669886 109151167241202910 160523670553963802) (.w4 386266073727177430 366276462723116255 44122690848754046 286903860530709742)) (.seq (.w4 396118316224023610 406242090993254462 169804682563881978 404130027875798042) (.w4 311527329042599450 394428599037003538 137863268619814251 136586795697374262)))) (.seq (.seq (.seq (.w4 53561367048950606 81418623436000362 55663513057305826 45251257947981238) (.w4 50739311349138670 244533475573040534 302938171727221722 160797483309149466)) (.seq (.w4 133351100280152070 160516278875663582 411729465761276566 50782841116634058) (.w4 24422109929082665 406242314268519890 112805995484876314 394426318402299326))) (.seq (.seq (.w4 304346964112082283 75093588368500510 44404672640255930 68470559805739610) (.w4 339952891494996774 46941129996832422 160516278881552506 411729466032595606)) (.seq (.w4 50783085929900770 244534940111023117 136455446849326878 411739919665923490) (.seq (.w4 127019653098577926 394426318175408850 57781265600981730 213855593622085734) (.w4 110134414347151526 361919106553679314 160657055000898554 76351519905878770)))))) (.seq (.seq (.seq (.seq (.w4 55814979221915122 51301715845383466 61153189658035954 2192608806504718) (.w4 169523203252489454 178819376480191854 331650650867434906 394428598943689950)) (.seq (.w4 136595059183096795 178807706975145638 331650650867435610 406242636392895318) (.w4 160516278881561822 50783085929767574 339256471047309137 286940341980956794))) (.seq (.seq (.w4 250446528866756133 112946878998056522 97607227346328326 45249101910574834) (.w4 85500650589979878 112248307028265350 46939278968294430 124483161060083834)) (.seq (.w4 8804848439861806 67775479540034842 411739855229357774 311527329042604038) (.w4 343376079407360970 108156865202815017 3591187600058674 200762029413564462)))) (.seq (.seq (.seq (.w4 111818462136441998 109009987463744506 8798019417474358 136164372639853850) (.w4 67775479540031450 411739855229357774 394426318175408850 136415938792729318)) (.seq (.w4 46942079456454174 286897525679918546 340095695074427130 404129246272227206) (.w4 160516279026003382 307910228054450838 65515596681647365 200809003703404694))) (.seq (.seq (.w4 108156865202815017 44965676925002510 207947488167919618 85789504383027506) (.w4 131951770013598966 286897525419221550 169665499796147334 109006366758998486)) (.seq (.w4 116460540120597814 50739934096729538 160516279140822238 386406811303748246) (.seq (.w4 251008928115043042 41308142902511210 157843215837236334 385695294094777946) (.w4 321092581859991222 136586675216516150 136452564945802118 107878615853632630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109989673870496218 406249139034587386 95917913386060906 67770282842850542) (.w4 189365127459964674 331650650867435334 46937500773324670 169522374588968158)) (.seq (.w4 386406811215532498 387243366632762082 88043228593332550 302940869152279718) (.w4 109009987416429014 406249139034587386 80999739620396138 55807596332647662))) (.seq (.seq (.w4 90143707819738546 90425199981430586 76351520001434834 169522374268628190) (.w4 50737791135060434 386406562184637878 291828328312766715 236940304204243358)) (.seq (.w4 131948497133574690 70163416884248826 75227024399599274 67204622504363570) (.w4 44685499101021886 90426587279459566 174172763251869170 50737790908045182)))) (.seq (.seq (.seq (.w4 160516278881552506 311527612502315478 394429376419005750 372008437010344674) (.w4 95773215929083426 136593100551948966 407368815774861882 302941607675239990)) (.seq (.w4 170375294681418782 8949163610677254 169522181198392602 112805166688440786) (.w4 327815637313596130 44132848482847850 247497183402594090 169527549745629090))) (.seq (.seq (.w4 288446385247424978 404129130285441686 63696111028076798 386266073543159222) (.w4 25403127409845635 136314232551178534 124483672196979626 332924984882307546)) (.seq (.w4 288446389533872850 8940226065663286 404130041095327438 394426318344751678) (.seq (.w4 19351616495135458 261284234675557362 13025774971851458 34411404927631586) (.w4 311381695134368478 13732361316670606 113937307019455690 411730853212785238)))))) (.seq (.seq (.seq (.seq (.w4 8949163610677254 286052499545981586 160516278881553946 394428603053580950) (.w4 327853277192817239 241437448423286322 65234254746027238 92123176793998574)) (.seq (.w4 160657020642330530 23154712049816282 127024312870186266 75940439953837774) (.w4 160516278844067494 394428599029932694 124482877643854551 65515003963452126))) (.seq (.seq (.w4 411728954704597714 75937382194417358 386265828991249630 287883302267693791) (.w4 781574654591202 302946946589859478 8940157346188282 339954845916922514)) (.seq (.w4 13734238199942822 169522181089988382 386398844051198418 98167015126576074) (.w4 111819862555962078 247637109105033674 13731399139918558 93101875236900638)))) (.seq (.seq (.seq (.w4 288454047416125202 406239466668100698 133352646691065070 394426318175408850) (.w4 128671193635039974 25688390540405098 136445637309962962 159809177047076138)) (.seq (.w4 113225407640969654 170367941879073910 404129130452554482 23151589668498870) (.w4 127024312870186266 160516420649160398 90425199967405894 61153189658035954))) (.seq (.seq (.w4 63693834655828238 61197410967560854 318419342945624453 111261787182014882) (.w4 111828331942969598 247910844637446534 61154594324680486 44685855890802162)) (.seq (.w4 63689028811688458 133352646691065070 311527329042607326 277157017740717002) (.seq (.w4 318419145203977114 57640529457909034 88038864915205930 136171824430131810) (.w4 160664240662841034 127024312870176054 160690439839092430 0))))))))
def a20 : List (Nat × Nat) := [(2871,10469777486),(947,6510198848),(2743,1356838807017330811543971545145),(452,129204294000718),(1141,3114339270946229842077688295587348894380003700435254345787)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 160516420541157845 101543801179286966 44122768199189750 311524374256093698) (.w4 124449876445833954 331090698939072886 234551056759590518 53554009759491542)) (.seq (.w4 90425199990474566 331650663786678218 344740641949026414 90146387973186030) (.w4 406239033251530038 170371974676679798 68759529507196202 286052499226956630))) (.seq (.seq (.w4 169530637846777370 386406811215532498 251579342845618914 75181287611394) (.w4 30901819745314746 57635620312518442 112241602328601014 170375294682603938)) (.seq (.w4 8949163610677254 286052499545981586 111821107910610458 311527328944034646) (.w4 128674449220250570 247628386017815262 137861485912195806 170366885047770774)))) (.seq (.seq (.seq (.w4 44686903602258414 174172763034290698 23160046463944466 107880458394603034) (.w4 311531233159490998 8940226058587162 386406811303743182 381473129497471714)) (.seq (.w4 26811705039852910 372039552720774690 44404024427752866 136447922069897814) (.w4 389493848922720826 107880458394602642 311531233159490998 22732980585704670))) (.seq (.seq (.w4 394420253656296730 67916215933184738 295623021280996066 288448854873279954) (.w4 63121036361401654 339250204675475342 136445637436441222 340095695071685438)) (.seq (.w4 160523438851296794 386258106430595734 291791371485129446 363880703961662890) (.seq (.w4 118574750833378178 241585521936247414 188099099996000034 8945633328175794) (.w4 339250204666440986 111827820947374678 44405604758521330 169801212135679578)))))) (.seq (.seq (.seq (.seq (.w4 340095695071677022 311527329008921822 411731398450287314 130220212252650210) (.w4 295620943393659142 154885404848761646 14003382341931310 323494916230946446)) (.seq (.w4 21043104347128686 107878615853630086 46944755060904694 68048502290972926) (.w4 62841301105577766 116472579158771982 160515175327147458 127025090308681142))) (.seq (.seq (.w4 22776080933923786 130255923521071917 299560407747469614 170788234493759050) (.w4 389495163153093082 75929861448599222 8937545924151042 216105739948993818)) (.seq (.w4 68052414713631574 81559678795581266 340095695071684010 131945271924559566) (.w4 404132596380402310 386266073727180806 69174757288684262 124488353738066094)))) (.seq (.seq (.seq (.w4 23442672444056314 92118001351855914 131951769897342270 81559386764411526) (.w4 116472578906203562 8940706777343426 404131024308211406 411737029243117574)) (.seq (.w4 386265829002253010 296896947297299402 133493607364501954 302096500043229186) (.w4 240876310128339914 84659415929564106 386256130674592314 127165673148028203))) (.seq (.seq (.w4 306459726087564234 112805170870816482 365989197866797738 169565526023279222) (.w4 113083300171686261 137012121980699038 128848475928464926 76214909879126998)) (.seq (.w4 389216097558010198 71496186925390 96054785414997166 165020926462206346) (.seq (.w4 110839931379323470 365989197866796822 28780831413047926 240882280975113298) (.w4 301436303590107878 134056140830742653 301366713308744782 20489869695061166))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110971851044749322 111822155997453394 329968200620380754 166849044971463062) (.w4 63827382626620042 110839991268607222 240877286164867074 136981959647898338)) (.seq (.w4 190632808593431854 96056434963721170 166292511595758838 133888582474861702) (.w4 126034104080473390 109287627205190014 164455197717369550 225543041732125046))) (.seq (.seq (.w4 365989180686403858 394426030487442038 119697657013772663 168254972591940082) (.w4 394745507266761358 119708209655123497 306464348546075846 166293388010785962)) (.seq (.w4 3600022415544646 166992793394675714 306851377955803466 208371130900089862) (.w4 330381256064961706 365989197866797562 9897420714742390 246786546656554390)))) (.seq (.seq (.seq (.w4 12322911875305042 238058056509358682 38358604381624970 168251918867563378) (.w4 71570143312154950 166292511595234534 7529612496538654 33143689256960582)) (.seq (.w4 23856024331551542 367536279550108038 213252869366033126 122093484176383214) (.w4 155867496631697770 256644029505536146 254384021667381462 394420146302947978))) (.seq (.seq (.w4 189226292812743019 106331061664159050 106750331980153922 127159973717680650) (.w4 277467293658448234 14848116415463690 5140249379799042 162911474925512910)) (.seq (.w4 33143689283306054 394421563652643902 411730909047849251 84800416444386478) (.seq (.w4 262830788029779678 126034104039178546 20477616221785814 169385330419892234) (.w4 155730779104676998 168116051744461446 35678003420932302 44686895197126658)))))) (.seq (.seq (.seq (.seq (.w4 44123696037954802 240877286164858082 386406811206099338 24003535222120823) (.w4 166990121762361670 182149807105048722 65519874560035846 365989197866796358)) (.seq (.w4 303406632714441334 411734564127313629 303368862529686886 28640089636798754) (.w4 256642594747515198 164879003561563810 301398563652444498 166849044971457614))) (.seq (.seq (.w4 44686100662784650 240877286164858098 386265828991246730 224127042412913015) (.w4 8092656946580722 190634101378583586 44687084203607966 169386786432156914)) (.seq (.w4 43981811659379266 386261387782596770 58767265699572682 347701244381695326) (.seq (.w4 70478372083934 330249009793672366 44544778767372866 394421885721323682) (.w4 382739423385594594 75653720958242286 127582370977350486 114211716766829898))))) (.seq (.seq (.seq (.w4 306599876143686150 155597338736927170 71582075785862 365989180686410926) (.w4 353095942869622 155731127080780718 136984807211084746 127160351802730050)) (.seq (.w4 386266073591910190 306745445652666191 155875983228607114 41036194167589918) (.w4 166992793117851658 306780372144296266 68475121237560813 117449323355375718))) (.seq (.seq (.w4 306741249375407302 306599876221144014 8101684886181710 75460572807402) (.w4 44544778792150190 256644888311572642 254384021667382414 394420146302947978)) (.seq (.w4 260581967834622690 121676773558256498 109289065763114382 7536295571041234) (.seq (.w4 254383171294396426 164455197717240958 367541046963671374 81708194426061066) (.w4 166292511595234534 394426009069623998 24418291606126859 208765922))))))))
def a21 : List (Nat × Nat) := [(2416,905319742906179723),(2886,794702),(2560,64306576907293904901570520318261067840),(1711,918844281589399616),(1354,18300255617837788946625),(948,5152286698126760882763837426892831),(1204,42207877508779946919617092903957430304),(2925,234985898843844601467530299058868748552140023438589983),(72,12507464479263953477663),(2155,69218530313807790789869641),(2141,512568838860429121483480498235),(66,4766878825697003064327380084195392),(1592,5843034821905101931660297826970253104496361483)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137151987660822753 302659230905470494 113234306709526870 96054785696272718) (.w4 166292511595758838 359675875500426 329962454038151982 394428603172847882)) (.seq (.w4 229757670464269026 121670919792690138 306883404199038282 300125998965527610) (.w4 35677063102276034 101544097463336962 44544778776020294 256644042203015330))) (.seq (.seq (.w4 386266073744346218 110127830060933551 306887329797442946 155870073615356986) (.w4 44544778760825038 386266073591916706 119001816480260627 41878652125908790)) (.seq (.w4 108016054736456878 297035705685714074 247068021633256518 24418291637622138) (.w4 170086441131639778 167130863545684302 330381256094843302 44124189790635254)))) (.seq (.seq (.seq (.w4 336019985571448034 365989215047191058 9781292186931830 28780831432049006) (.w4 114077803966962770 394428027704246398 127543648755854050 127300896068277762)) (.seq (.w4 330381256094846494 365989197866797894 127344030494560886 120410673195847049) (.w4 127297356830805378 499421227196946 111823766608741170 3589091850134690))) (.seq (.seq (.w4 101552180284163062 81704994716845302 166292511595234534 394426009069623998) (.w4 358391610066971362 169526652094709990 360361150076749730 44687084026401502)) (.seq (.w4 84797667565962482 302096701965667542 9368249355413710 164456924287799830) (.seq (.w4 365989180686403858 386266073661379190 129556458095020571 34273175663351302) (.w4 287185825197524610 304488594828892650 7532232447827310 162627134955126794)))))) (.seq (.seq (.seq (.seq (.w4 112803036252281918 36948686817006146 89863182282588162 133911855606735238) (.w4 44123696037962618 44544778811147490 301393327934875810 120691456605882730)) (.seq (.w4 301674652775162250 394428598877880586 113083317291878939 360360437387169506) (.w4 44544778806037650 155875983360731298 302096701965667542 126038252705358230))) (.seq (.seq (.w4 28640089960022282 90996855876688978 386266073796909758 129552249165228035) (.w4 117867893671919806 133774756151493902 42576133314380158 199081048089763174)) (.seq (.w4 360362417189880794 255087571670204630 165018117530786942 90996018561230158) (.w4 4442291241422038 120686393029370246 301389617209216510 367541081334681934)))) (.seq (.seq (.seq (.w4 101552180284163062 62559172972710802 45107745906690578 43981811659381002) (.w4 109149273210955938 301436303590105482 231446422763544313 108022935164354802)) (.seq (.w4 169387645485002014 169945536035883578 330381256064968910 96055000143561966) (.w4 65520892285619230 81699471389034034 166292511595234534 406426469903173534))) (.seq (.seq (.w4 12036858549967089 34974011045518546 116610284365486238 114211734067023390) (.w4 228209249821985790 388656764227883602 406388729965520206 155590428155381662)) (.seq (.w4 330381256064963234 90707220400638634 65520892226110726 81699471389034034) (.seq (.w4 166292511595234534 386406562184628346 109285956292085663 167834589687649498) (.w4 44544778768558286 388693546157942946 136730664027100961 58342046648216522))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106901983076486702 330381256064967106 365989197866797562 118820888012722806) (.w4 109282919654566130 155593245794180042 166292511595234534 7540672173113494)) (.seq (.w4 634201344245770 155731127080780726 260622680852996586 239890633245134317) (.w4 221739448431873082 108019915819260198 211320583712743162 127158101278529970))) (.seq (.seq (.w4 166849040688291054 70478608143010 109143586594956462 55804413671836698) (.w4 330242846487020790 254384021667382414 106891069591196298 44123695981073102)) (.seq (.w4 68614600417936610 386266073542106238 301953026649005295 260579018177447546) (.w4 33143689344648050 169385399345414294 155730787694611590 248756837462512266)))) (.seq (.seq (.seq (.w4 44544778768549702 365989180686403858 302102216491078262 106937094683040446) (.w4 13874048135270197 367540123683718106 111823766652916302 3283553330996386)) (.seq (.w4 388371668371573758 44686100381507922 386265828964762866 306318504411179807) (.w4 108021754153078594 168263072668787594 70478608143010 44685855582921902))) (.seq (.seq (.w4 109006259575915762 394428598936733818 239610798956915071 127160218466191802) (.w4 304072666179905918 3593927858262350 104218852771430402 166292511595758838)) (.seq (.w4 373775621652816278 13866450193553649 271699624713718842 127297803404510178) (.seq (.w4 155876090941738062 367541072733475502 45820134895452262 336012095666718450) (.w4 365989215047191058 256644042201830006 28780831432049006 373738469982542930)))))) (.seq (.seq (.seq (.seq (.w4 106336420621822922 116745305155767546 111823766719234994 248755604564157602) (.w4 65523383265199094 225533184488179250 365989180686403858 301398550684570230)) (.seq (.w4 133737893547289314 355092901860878 31033627847498378 256642573271105686) (.w4 367540969614283474 246928680276921374 166849388568842570 365994966091104950))) (.seq (.seq (.w4 302096865178882678 108308837234748362 110132932338060730 382602762697512314) (.w4 111823766381462498 302525301083542098 134059993201316562 113235337655291614)) (.seq (.w4 166990121762361670 330381256075454670 45811411858426694 45107745934345970) (.w4 43981811659381002 301680004116981922 302095112668651910 386406811149734222)))) (.seq (.seq (.seq (.w4 109285956354354115 167834589687649498 44685816904624334 109146997064271090) (.w4 58205625761500186 162908610160037078 70478423598250 81699479979238574)) (.seq (.w4 166292511595234534 278214867111971870 108021483574857353 204567670971239458) (.w4 44685855663657646 109006259575915762 367536288140042630 492974437762010))) (.seq (.seq (.w4 394420223704892210 23861031199419106 320538866178395194 12877817447122234) (.w4 256642594670968846 164461824798165434 301964309446729442 301391425390448126)) (.seq (.w4 70478411014538 44544778768557230 394424162107205794 190635397553171170) (.seq (.w4 44687083930720602 386259111635911922 130400530834563447 257060954545658154) (.w4 21462615278028918 106616432117482550 121536096304303278 303963350433603970))))))))
def a22 : List (Nat × Nat) := [(904,332155471153673407901324052143486955634734),(2887,40047760251846287674291505721154019359),(2146,7637870890802578456640),(2141,596758130965276989422939217950),(2159,1084474975865085921296980197690383856425505217226035426368615891498856839452916335386416299243933882446817794162841337867)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 228212140336816573 389214555754539942 302525301086822802 166989782677791094) (.w4 330381256096032974 96054785416693574 166292511595758838 386406562184628102)) (.seq (.w4 105489385602591555 217662488501791458 289989700091972642 70478422151854) (.w4 44404019794486446 109991421994403050 212026045184149254 394421911669771270))) (.seq (.seq (.w4 21470469575256802 207383511761095766 122934301405811006 367539255986951998) (.w4 67768457204270918 228350214929058950 365989197866796922 3495040741872246)) (.seq (.w4 30054989303977809 108019774080617874 218787401509308574 123075038991821178) (.w4 212024666196744230 63266670247877694 164455197772155510 155730779096683230)))) (.seq (.seq (.seq (.w4 50465606038000262 44544778800269178 81980929185351954 166292511595496686) (.w4 3495040741870646 257057621643297469 137013994395337786 77910000237740170)) (.seq (.w4 136735680607751850 367541046963671670 109996429585482742 28640089640993350) (.w4 15411507949054922 108861609272214062 301109580893851318 367537430528722530))) (.seq (.seq (.w4 365989197866796626 20485136531001974 255087571670205126 15411507948399562) (.w4 20488521103508014 255087571670205126 119240600678499386 123077315149365386)) (.seq (.w4 367545140036439462 218468956823161910 130535607550673154 246927958561330518) (.seq (.w4 166849044971460098 394421911669772938 118999011871985279 129132051020191062) (.w4 300971102698540722 166990121762361670 44544778769601166 20485136583436450)))))) (.seq (.seq (.seq (.seq (.w4 394424595770703882 121955083234610815 108864429862136778 77899954351448230) (.w4 56929243905852770 166292511595758838 71457757400374 198232502982255790)) (.seq (.w4 76218539080486306 393297536298323026 35680258445088746 47500901934891010) (.w4 166292511595758838 302520267222484870 329961749530090622 215445702492367818))) (.seq (.seq (.w4 347977002818538745 71457694877862 44544778792150190 111823766526044322) (.w4 189550000347619778 213012238422183333 215408005381164450 111823766608748930)) (.seq (.w4 389631842045731218 225541907525207030 365989180686403858 394426030487442038) (.w4 392317673056348898 63263577718205290 110134095463820002 304493581538630398)))) (.seq (.seq (.seq (.w4 67352970613818358 90706670643776402 44968249649071366 109991421994403066) (.w4 386258114967700834 232994864642370506 21468907473275938 120682548850131798)) (.seq (.w4 128112740519969858 244816247696463190 92256784679509046 211042763778497182) (.w4 155870765080052802 65514643047780678 109988084514752378 44685602273953542))) (.seq (.seq (.w4 5001255681328370 115625031813766270 352468751028878 166988472586797998) (.w4 386266073561502026 206676597615864550 373452365028720898 5003033530010682)) (.seq (.w4 182188207356975870 94225679349257290 167834589655536194 34410502737307854) (.seq (.w4 44131285035189238 47500957522789602 44544778788341330 365989215047190214) (.w4 48487747775304310 386266073551145442 155304580878729359 110135934521512974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 178247626403422570 57215348959286582 345161570291092514 168260959826020550) (.w4 3600022416462478 47500957769465858 90706670643776402 44968249649071366)) (.seq (.w4 109991421994403066 164877706422455654 329962454082327122 360264573722624142) (.w4 109286256935505505 5846011222491574 182196681065431598 56929763692061034))) (.seq (.seq (.w4 48495233842349302 28640089636801946 394420494172225674 114215401731031207) (.w4 84795859666406398 115621397992375902 11188778738450598 133920518708203146)) (.seq (.w4 1196352738366978 256642594670968846 165026703191903958 5005413176119886) (.w4 122515666592926178 155730779314397566 367541051269124742 71457546764462)))) (.seq (.seq (.seq (.w4 96056434668414126 81704994716845302 166292511595234534 234407506105539262) (.w4 394428599031896570 108297748827384643 389775066262044815 365989189276603102)) (.seq (.w4 128821882247645814 112948734473216254 241024843847768734 254104883275566714) (.w4 114069201401747206 121526973949349106 34410769025280206 65523383265199094))) (.seq (.seq (.w4 61011060600801146 166292511596283142 112803165045197878 164461833342880374) (.w4 34457288172579786 122093076133257641 116991764520575426 109282919756147590)) (.seq (.w4 63266519786654774 117070193844620294 66783604035620161 305755584351240598) (.seq (.w4 4999893944835870 168256424105943530 70478422151822 44404019794486446) (.w4 44544778779297002 94227105125705890 256639828992788230 254384021667381462)))))) (.seq (.seq (.seq (.seq (.w4 394421563652639878 21469198370712290 212133313125878990 110833080696772330) (.w4 246929766767204478 182188177121807610 67766550264612678 44544778767376102)) (.seq (.w4 29625866318194850 112808860101050378 394428603308245874 137297084498084683) (.w4 173466309634628254 114215247168474158 49762446927006806 48073253364635618))) (.seq (.seq (.w4 218778218876184558 122090718297523018 254384060499302438 63266670316428414) (.w4 169945535963400822 166990121762361670 35677406420478158 50456389190352898)) (.seq (.w4 96056078183368570 44123695869396214 45107745906689250 365989189276600602) (.seq (.w4 389635093253001846 233983227940112262 386265828991249690 137018929575004443) (.w4 19492788549786722 304064075893120090 132082272412565822 166849044971457918))))) (.seq (.seq (.seq (.w4 36380750603817610 20487386991494170 633797613125642 121574042572489526) (.w4 23577246806642005 39344015739520006 34130002719607890 230461358883154858)) (.seq (.w4 370353919854710146 304067069576675470 39759270324152526 97884373010284546) (.w4 90715565520389350 165019736692819206 256642594757356454 44687084175297642))) (.seq (.seq (.w4 302520306064491762 217091206222949322 65516605811397690 365989197866796358) (.w4 10171589944480374 182188198767955026 365989197866796358 302520267222487670)) (.seq (.w4 394426880770776146 132223525301816527 71395717396370946 21184357224622722) (.seq (.w4 10211261142076498 217091615215256234 48063370655105150 115336164935018478) (.w4 121538819299675142 255087571670204998 302379529684720766 113222818))))))))
def a23 : List (Nat × Nat) := [(177,17357406084131019442805668025773133822931744571418),(2787,40561465678753699993070746772533300481842377621644),(1727,326710122880531836488797303576579793297472),(2768,918820091125563422),(35,1225019232899801105),(582,8670888555080814542912),(863,277758152659051939082242354350055660357906393843127505235487668076083308488580876623448038598565637120011)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67767602574729621 166990121762361670 71457521739982 44687083914994862) (.w4 225534009122948338 365989180686403858 234407506227434102 394428702111111674)) (.seq (.w4 233422415601707746 197384875265167066 117867893461950970 640618001531702) (.w4 111116200915435530 254103568923427766 63266670245775202 170086273451756150))) (.seq (.seq (.w4 4156852030214470 44686894952154522 43981811659375858 365989215047190214) (.w4 367536086233846390 115617313494206346 330381256064958606 280527033764752330)) (.seq (.w4 290701084130610350 111112966643846014 11189285547475502 133915716789929018) (.w4 370353580584409470 167975288486175182 84233441956926122 365989197866797970)))) (.seq (.seq (.seq (.w4 67917054442672758 3588958532076886 256637518300512258 36662989742735942) (.w4 633797612994566 329962454038151990 133736918582111178 254667970643433838)) (.seq (.w4 21181587046210658 411728254713269330 319547136754909502 36665596972175070) (.w4 351863067312574 256642594670838582 339534222315556566 115617880632665250))) (.seq (.seq (.w4 301674489228230798 155730779314391322 3600022415676038 71496206975990) (.w4 44687083962573998 44123696037954802 240877286164858082 406245900739092874)) (.seq (.w4 278977997974875082 58344229668460294 94228917754599306 54537832032704858) (.seq (.w4 65520892285619254 81699471389034034 166292511595234534 303049966819018630) (.w4 123080983142665166 58347687090523554 111822276256536458 67772069509276834)))))) (.seq (.seq (.seq (.seq (.w4 330381256094845050 44685889956546818 240877286164858098 228393796234191242) (.w4 128143821812860905 133774210474385662 329266609078868258 254112725815332450)) (.seq (.w4 67354104808015714 45248964439771122 44123696037954818 279861467121648866) (.w4 109012353835140342 383865496062592598 71612234206351990 113930443845997709))) (.seq (.seq (.w4 71568373851036318 114212550098226346 215128965553263354 63266670316426286) (.w4 35682143919213174 91700556099290138 43981811659377438 44544778763576206)) (.seq (.w4 302094498525816994 301674545111828962 386406562041633114 114217118728694730) (.w4 111116333718118062 198229807000781610 256642594696793738 53275455216750294)))) (.seq (.seq (.seq (.w4 345163722111781994 57071849981027490 301674545103833570 166849044971460954) (.w4 330381256094847626 44685889956547398 44123696037954802 240877286164858082)) (.seq (.w4 406245900739092874 228393796234183690 130393542810474813 124628923657817390) (.w4 78045948889334166 81139347727394810 67768427197695866 55804413671836914))) (.seq (.seq (.w4 44123695869396214 136731544781915362 280250536655137738 132088414233496610) (.w4 44685816904621818 394420142203798770 124624895043475163 305760746892624562)) (.seq (.w4 124670267065180650 80857309933931497 124626380988683954 77341990930023578) (.seq (.w4 229757431002768962 155870326861275626 3593927857214126 71457522253934) (.w4 107455127576716462 44685855568370590 94225816551752946 169389969235052294))))))) (.seq (.seq (.seq (.seq (.seq (.w4 365989180686403858 256639828992791158 254384021667381462 240876963856977030) (.w4 278989289443896266 58342331350849286 94228917754604830 109988011512238658)) (.seq (.w4 65520892285750298 81699471389034034 166292511595234534 386263256001616574) (.w4 192599688870014239 21325902247963418 360084116369377450 330381256098647866))) (.seq (.seq (.w4 225534756499163394 116606040937924486 44685855568370590 43981811659375858) (.w4 386261387782596770 15270611393555402 128849356044436138 258609977539110834)) (.seq (.w4 5136950639001842 132091455258957982 167834589642296562 330381256064968910) (.w4 55804413671840010 44123695869396214 165023933174711522 109856250543415702)))) (.seq (.seq (.seq (.w4 76359306643186962 492617955480182 28640089636799282 406389567280979026) (.w4 386406562184633022 224689416825769203 14285115030048058 304067537838217374)) (.seq (.w4 81146378500248238 62559211627283702 166292511595234534 304110564969351046) (.w4 10214379290037841 365993888052612402 303047033363960438 19460204046388174))) (.seq (.seq (.w4 24003535003386290 155589332798341410 367541046974026058 386395648305726022) (.w4 8521529844935626 132369657382767862 393155944292355022 256642594752759418)) (.seq (.w4 165018117548739634 302384748290581778 67777502642906274 3600022491826298) (.seq (.w4 330381256094843514 96055038832609094 45249870654145782 44123696037954818) (.w4 240877286164858082 386266073538568586 60589525677222630 123638006047377602)))))) (.seq (.seq (.seq (.seq (.w4 117871007322806590 168255002424844786 44686207850975886 109991421994403058) (.w4 57960697583832090 279017149565835277 217657090859666606 169387645621306990)) (.seq (.w4 3593824727402246 71457522253934 81699776352822446 109004541289104614) (.w4 44685692596849694 133639464428569842 166292511837854190 386255739970068862))) (.seq (.seq (.w4 110972713236671434 108020757679772498 167130902266323442 44686152202392226) (.w4 34133915770881266 3031664080169698 133772282120836046 109282919663212550)) (.seq (.w4 44544778800277710 155876090734913698 110133996515732426 1197306087154162) (.w4 38070368931348494 256642594858798730 111818608316714718 4160988245993758)))) (.seq (.seq (.seq (.w4 304492683637755606 367541072744092334 39759429262966886 109003480698912770) (.w4 50463596136041686 166292511595758838 394418514351692478 109291212098611938)) (.seq (.w4 130964747709652754 365989197866796558 115625169012067354 306178358620564426) (.w4 208650990962284794 68049159128418970 109989278527589522 31034546857905322))) (.seq (.seq (.w4 344599827129369742 33143689252118266 169381009890942014 320249496970922258) (.w4 44544778763575678 166286099449456802 39760043568080042 155733184167090522)) (.seq (.w4 240877303159394630 386266073815390714 123649864452051591 305760746892624562) (.seq (.w4 305517939600859626 8521260577525013 44404019794480162 109991421994403050) (.w4 63265029612309534 240877230296998282 305438866283768778 102599738))))))))
def a24 : List (Nat × Nat) := [(258,112160655654976),(1622,112155421048862),(396,512568838860514690426156351519),(282,512568838860352543797140783135),(1982,214030523092754475630826168770855541586243282129903620),(1185,1085496716503400512),(775,39050271340109849065941268525991862303),(782,796714262199984999259562092562278460654885647160298324102527552348627819548426244)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 133633576043094513 352073761493638 330248348535554990 112803972456321742) (.w4 155731165643739714 3593927857214090 81700167439810562 320251683109143782)) (.seq (.w4 44544778763575678 302100369746110626 36387609361319474 394429208756820486) (.w4 15270611312814818 11188941731725942 20481301128741010 361595515645142))) (.seq (.seq (.w4 255092747132145374 393153586196585598 39759880487904418 109008153367617918) (.w4 81704994956706826 44685499119635114 44544757262517238 367546033616519170)) (.seq (.w4 233983227883098742 386266073796914458 30056767666297339 92265373444582346) (.w4 1346533815331554 25825331540335694 391606173994652278 169381099997823238)))) (.seq (.seq (.seq (.w4 90707933335329034 134477769018512458 44685499067204862 43981841689811438) (.w4 120826876942157042 126171847757861442 392169122701355978 93945960810746486)) (.seq (.w4 122662305446429066 134722334411263490 176702954040405338 257197762140907306) (.w4 134474951456785662 365998501016833242 233976763752449274 122665118649883142))) (.seq (.seq (.w4 394420253649603946 21603765220705531 128285706127347442 249046704683160958) (.w4 335449167217101714 89021652010992882 63546719129766510 394420927964056334)) (.seq (.w4 44133521951795938 200482298144558362 284512908114597794 392169124025278946) (.seq (.w4 93945715976375402 134477193461698190 13591405021700830 134904022980300290) (.w4 122665118649883142 91245046186191818 91560935494321958 200483118446479446)))))) (.seq (.seq (.seq (.seq (.w4 134486638321142878 48212174058227194 13591405021694970 134336649419882758) (.w4 93945716010986778 63546719129770502 386258153639447310 44132486645001162)) (.seq (.w4 47926691853444810 164453123183021274 406242859798170082 394420927954491910) (.w4 10912539120403707 2041735146177498 27374474689191106 25970861932609542))) (.seq (.seq (.w4 203859031685146410 111256985586434690 13581449324990186 164884140342447618) (.w4 234408360806257234 63831591464796782 394427980219745526 284753346008525542)) (.seq (.w4 392872656660529806 403709086730622694 110833175164428182 182193915067307682) (.seq (.w4 69033647231796934 305190693133682258 44122583556620910 164738266094568694) (.w4 43981841865576966 333346815360304370 122655437772105890 134904036234956522))))) (.seq (.seq (.seq (.w4 13584854864299258 394420661771898074 239328055770589922 230185703491309298) (.w4 201043615932678890 218918909144665370 111263028585635606 314059809213975010)) (.seq (.w4 44123936471190434 328975234189698378 278918554352423646 86205669446323481) (.w4 134626078623206090 230181554639667746 112386596066099950 97891433778975306))) (.seq (.seq (.w4 335874128432270242 156996080757969526 170091998696377434 134478202746765574) (.w4 22592110070145758 394420498364698114 395825429416415595 278843187202693530)) (.seq (.w4 278911708322664966 30473873417901145 35254743222780078 111261873259359362) (.seq (.w4 20902809125847302 194854829351349194 109571159206724114 12601861407053222) (.w4 118012234642033754 288306338195811274 70555603642450 406242361812522318))))))) (.seq (.seq (.seq (.seq (.seq (.w4 115756998749126918 62559211703310842 111964215081282506 25970273522228046) (.w4 394420206501829590 129699643963513231 45248848683665350 44405304006870606)) (.seq (.w4 335880055751378150 48205306486919902 230181198207717862 230602487361113210) (.w4 131097659764707690 134341086195683054 115756865505267102 406245900633312770))) (.seq (.seq (.w4 44123858268302282 87471362189238382 34692124044887550 278876253165792386) (.w4 156858968201431970 44828890824245842 115756998749126918 314059809223678458)) (.seq (.w4 134341086028827130 22635588013206810 313502069324062613 387386231098117402) (.w4 52285710013376878 329538175497602294 170086441163236486 314059809151060450)))) (.seq (.seq (.seq (.w4 53836206095404110 387426908975205790 322547175767876557 212451521695915029) (.w4 70392372199582 394420103487890066 134618042902946135 128290744015591754)) (.seq (.w4 118010130188535238 78744190299614418 386266073540136698 118008961784382899) (.w4 56650006793494194 236091094576202982 313502069213045710 162352708081749750))) (.seq (.seq (.w4 110833175164168962 89870470659637890 233979607009919362 406242859798170082) (.w4 126175275149236742 89907858592040186 187684773042003937 52289545502003742)) (.seq (.w4 44405810833196626 393442268087387382 333338087683327210 349392100214646946) (.seq (.w4 89862348804655466 122655437826753786 134904036234956522 113794493903121354) (.w4 313784128057846706 123782729412058862 134761099448222290 169387804353176434)))))) (.seq (.seq (.seq (.seq (.w4 14437492111121894 104218603412456910 134476725316159058 44685499067204846) (.w4 43981841689287150 89021652193576178 48487421633695466 134899762478385350)) (.seq (.w4 120830274144770566 44826820734030402 229860855057034186 201047279643068290) (.w4 313923044830946006 79025579430185442 134475110366251642 386254674701656798))) (.seq (.seq (.w4 98598723842845642 386259055546403746 77414927993587 24559458392801302) (.w4 264668918103218742 98590723316064986 314058228683440538 170084697152619754)) (.seq (.w4 109998744697899490 44827769930975430 115756865710919418 386266073549576698) (.seq (.w4 285490790753010923 14426904677523338 924420035685322 123782729436955158) (.w4 118011916962571122 62984026093366218 393013394392416894 14427338570538930))))) (.seq (.seq (.seq (.w4 67346068922762950 45251206367872198 112382996924531942 233557274430607954) (.w4 370352060005156098 170092424050320550 79025579430185442 115756865580502430)) (.seq (.w4 370397672884211050 104078428817533813 56789429892352342 328983935737857270) (.w4 290808893212267230 154323374005616746 26257164452560910 328103894043656926))) (.seq (.seq (.w4 371908508943583766 129693373006153402 25269584259648586 111262551876903682) (.w4 48487421338260194 14427518937139398 386257780147687150 37366599093431242)) (.seq (.w4 43427490242691366 319266769883169302 67205327165789386 63124120147920574) (.seq (.w4 328096124440226762 44405433104013342 387524674967897790 14435172606479266) (.w4 292392686 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1662,13690847296),(1181,1940377189240602450666182001403588736876519441),(2782,84415755007608313004662448532622115023),(1638,2609376405995570518622671350254884818040127517),(1635,7834675126081437948818266733684889100761155840785605982404637),(2291,53337869791297688302459704458004906013),(2133,1739667762520898512929391177412114863750365213),(318,505139988739585452084839383070),(700,347130055922519317706221034691860882604158),(314,4766871396846217998249839819292702),(2028,212356968438259640935643276227592656723985),(2631,23295291838438021483121126572617752660778930413598),(2341,347129889687865443748902828639718219014174),(2240,3579462907846508991962683384978615154690474001),(431,1833381286234784501381650427982005829383946863612235220693163281088544),(2230,31707999266286024448762885534416007235274610150643175882966480459848272679532927968845841)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 44273242586686169 169947657679995142 406242859766846178 122655132770962794) (.w4 234402403623701114 347984062574341066 67916500712758162 134898250609265274)) (.seq (.w4 122665118649883142 300373102681992138 326159243106394146 296744996345160058) (.seq (.w4 21893357444727530 9221786936607906 284407316252525206 391043215508712817) (.w4 406242859902241926 134763285505051818 38219150190554058 300978777774038050)))) (.seq (.seq (.w4 32863442930048086 352758516721844994 330103191393608574 131109462594888962) (.seq (.w4 13589845733221242 122655437785989782 134904036234956522 120830274243985670) (.w4 182186626538211142 225533184488179014 365989180686403858 63871423238843338))) (.seq (.w4 394417509341536125 57210358209487615 158404864467730718 500301516701994) (.seq (.w4 26256597880079190 134337328071384990 14434511064599722 120823801726570222) (.w4 52679675849543102 110690603784537690 162950863940686358 197252242179169781))))) (.seq (.seq (.seq (.w4 326730748760097486 66359789593365950 315185606006871054 120823415156310638) (.w4 48487421304571158 292243325245394054 169380971148807930 43981811659379266)) (.seq (.w4 63836423315718554 111265382093098398 67345239716860986 365989197866796870) (.seq (.w4 394420343944321542 4862247754115810 167697902442844526 20196656612711966) (.w4 70388071858498 25826134443891534 131097668354648958 162766309170029434)))) (.seq (.seq (.w4 392310917908865138 234401682180607110 134900626030923498 120830274243985670) (.seq (.w4 77056873756165958 44544778760819770 43981811659381002 394418758985918626) (.w4 25228538398452454 123779172912669446 57211852867702042 78467487151229034))) (.seq (.w4 112382296848403546 48531037015575634 259736409940368513 31315094071746074) (.seq (.w4 25826134419636242 48488065521757054 134483588726456730 165018134994168746) (.w4 333346815119528526 56933873934337250 44686151904332458 122655438009337074)))))) (.seq (.seq (.seq (.seq (.w4 114074887958367978 233979607009922810 137828355975482730 277051609220196090) (.w4 279999318394211774 111826184478857314 134477253742755842 13593565174503942)) (.seq (.w4 386266073544858106 44124675312883811 76073755992203386 34978928934595514) (.seq (.w4 219631611858587278 210895128459674370 134477253645109830 13581878821719786) (.w4 134759677928738306 386261190217639702 44405414871935946 105766853479962106)))) (.seq (.seq (.w4 17666156244043354 53844181897118194 110694035472975626 391746198407021158) (.seq (.w4 25831464643533742 42301573132517478 284364208034359062 89020311844618626) (.w4 234410684404010398 115756865618250922 394427980290791930 381476681424939746))) (.seq (.w4 111820042907625506 391323835536049206 134344569468948110 113930439346171162) (.seq (.w4 233977348066845390 117984580563184586 83951657749261522 48205306515236550) (.w4 200527773257108086 200483951997296725 14434249086537358 41736742330633966))))) (.seq (.seq (.seq (.w4 134341086006813390 107882425216085274 41775637574519942 20203678861433565) (.seq (.w4 391743586963620162 386441750584820362 314206718552115293 131099364897393410) (.w4 391043215508712166 82684547992062526 233981093165075062 406242859902243554))) (.seq (.w4 394428598712339510 118017509008246531 106047443505319670 176846994358602706) (.seq (.w4 204009033303265806 349109551171437138 348539252586516110 134336649360380638) (.w4 386266073481940330 118010130100423139 44122558037558862 170086441163236486)))) (.seq (.seq (.w4 5529134032031134 348260913055203350 137861533312681006 111825978633423994) (.seq (.w4 53836047266550278 315326343445682742 111256461612884734 120823415198520034) (.w4 14429335665314810 31149958269840330 6263640873967502 216966744579202))) (.seq (.w4 157838147640557570 386395562430239106 114080131756403582 315439933863297286) (.seq (.w4 385976012844244418 128285822027760230 169942263160442302 175159763767860166) (.w4 67204446697227846 44720700625716814 0 0)))))))
def a26 : List (Nat × Nat) := [(958,61662596200606388068089886),(2020,302194670505893012291482515228220310396945),(2908,4766871396846328602151988899676207),(2239,21270224108097482360977849843628507168),(2600,505139988075448628832836845598),(822,505139988739585461980444033054),(2745,23097932889663106749411126059982888977),(448,319899324276489918814345242485603629768721),(632,180358986803385569031744498719960618301444692126474272),(2744,11752003507620896871927446550220006377861836084195969613414417),(2802,166134373296619762571684486094169557374376333688414225),(317,758417227867544376237962948519774975572441522994842750706295402906048561366662120905124965656475051495857787851697802419257963945992)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 39).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 32 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f9481e103b207040dc7f70f681de237146ae8cee16342a3c5470a87150c29d05358a451480266847608bb111620d03fb87d10d70194c2ff05de0b62160c29e053b0a7412e018a030506020c001590203027e006c00b0014 else 0x287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a1214232840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9fe13fb27f44fe49fc13f7) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b else 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b4296652c8a5894b0295e52b8a5694ac295652a8a5414a7294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b149529245244a48148f291c5234a46148b29145224a441487290c5214a42148329025200a3f147d)) else (if page < 6 then (if page < 5 then 0x2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7d94fa29f253e0a7b94f629ea53d0a7994f229e253bca7714ec29d453a4a7414e729cc5394a7214e329c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2aa0553caa7154d2a98552caa515492a905518aa295442a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951d2a38546ca8d15192a30545ca8b15152a28544ca8915112a1e5438a86950c) else (if page < 7 then 0x2b30565cacb15952b28564cac9158f2b1c5634ac6158b2b125620ac395862b0a5610ac195822b025600abf957e2afa55f0abd957a2af055dcabb15752ae855ccab895702ade55b8ab6956c2ad655a4ab415672acc5594ab215632ac45580aaf955e2aba5570aad955a2ab25560aab15552aa8554caa91551 else 0x2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cb2b945724ae415c72b8c5714ae215c32b845700adf95be2b7a56f0add95ba2b7256e0adb95b62b6a56d0ad995b22b6256c0ad795ae2b5a56acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd1599))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2c4c5894b1216222c425880b0f961e2c38586cb0d16192c30585cb0b16152c28584cb0916112c1a5830b05960a2c125820b0396062c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafa95f42be657c8af895ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc25780aef15dd else 0x2cde59b8b36966c2cd659a8b3416672ccc5994b3216622cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb26964c2c965928b2416472c8c5914b2216432c845904b20163f2c7c58f0b1d963a2c7258e0b1b16352c6858ccb1916312c6058bcb17162c2c5658a8b141627) else (if page < 11 then 0x2d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b4f969e2d3a5a70b4d969a2d325a60b4b96952d285a4cb4916912d205a38b46968c2d165a24b4416862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf059d8b3a96742ce659c8b389670 else 0x2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ed2dd85bacb7516e92dd05b9cb7316e52dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b7)) else (if page < 14 then (if page < 13 then 0x2e885d0cba117412e805cfcb9f173c2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca4b9397262e4a5c8cb9097202e3e5c78b8e971c2e365c68b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b8517082e0e5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa else 0x2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec05d7cbaf175d2eb65d68bac97582eae5d58baa97542ea65d44ba8174f2e985d2cba517492e905d1cba31745) else (if page < 15 then 0x2fac5f54bea17d32fa45f44be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bdd97ba2f705edcbdb17b52f665ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a62f485e88bd097a02f3e5e78bce979b2f345e60bcb97962f2a5e50bc997922f225e40bc7978e2f1a5e30bc5978a else 0x30366068c0c1817302c6054c0a181330246044c08180f301c6034c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e52fc85f8cbf117e12fc05f7cbef17dd2fb65f68bec97d7)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x30b8616cc2d185930ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c else 0x3148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d31186228c449888310e6218c42988431066208c40988030fe61f8c3e987b30f461e4c3c187630ea61d0c39987230e061bcc36186a30d2619cc33186530c8618cc31186130c0617cc2f185d) else (if page < 19 then 0x31da63b0c7598ea31d263a0c7398e631ca6390c7198e131c0637cc6e98db31b46364c6c18d731ac6350c6918d131a0633cc6718cd31966328c6498c8318e6318c6298c431866308c6098c0317e62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b0c5598aa3150629cc5318a5 else 0x325e64b8c96992c325664a8c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7b98f631ea63d0c7998f231e263c0c7798ee)) else (if page < 22 then (if page < 21 then 0x32e865cccb9197132e065bccb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa195332a46544ca8194f329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64d0c991931 else 0x336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc8998f331c6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb9976) else (if page < 23 then 0x33f467e4cfc19f733ec67d4cfa19f233e267c0cf799ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8 else 0x34926920d239a46348a6910d219a42348068fcd1f1a3d347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd121a2334446878d0e1a1a342e6858d0a9a1434266848d089a0e3418682cd051a0934106818d029a0434066804d0019ff33fc67f4cfe19fb))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7234e269bcd371a6c34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a else 0x35aa6b50d691ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa6354a6a8cd511aa135406a7cd4f1a9d35386a6cd4d1a98352c6a54d4a1a9335246a44d481a8f) else (if page < 27 then 0x36386c6cd8d1b1936306c58d8a9b1436266c48d889b10361e6c38d869b0c36166c28d849b08360e6c18d829b0436066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb4d761aea35d26ba0d739ae635ca6b8cd711ae135c06b7cd6f1adc35b46b64d6c1ad7 else 0x36c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b50369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e36786cecd9d1b3936706cdcd9b1b3536686cccd989b2f365c6cb0d951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d)) else (if page < 30 then (if page < 29 then 0x37706edcddb1bb537686eccdd91bb137606ebcdd69bac37566ea8dd49ba8374e6e98dd29ba3373c6e74dce1b9b37346e64dcb9b96372a6e50dc91b9137206e3cdc69b8c37166e28dc49b8537086e0cdc11b8137006df4dbe1b7b36f46de4dbb1b7536e86dccdb91b7136e06dbcdb71b6c36d66da8db49b66 else 0x38006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f94df21be337c46f84df01bde37ba6f70ded9bd937b06f5cdeb1bd537a66f48de89bd0379e6f38de61bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba) else (if page < 31 then 0x3890711ce231c4538887104e201c3e387870e8e1c1c37386c70d4e1a1c33386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a3810701ce031c053808700ce011c01 else 0x39147224e441c87390c7214e421c8339047204e401c7f38fc71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c49))))) else (if page < 48 then (if page < 40 then (if page < 36 then (if page < 34 then (if page < 33 then 0x399a7330e659cca39927320e639cc6398a7310e619cc1398072fce5f1cbd397672e8e5c9cb8396e72d8e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b else 0x3a20743ce871d0d3a187428e849d083a0e7418e829d043a067408e809d0039fe73f8e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce) else (if page < 35 then 0x3ab67568eac9d583aae7550ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c3a7674e8e9a1d333a6474c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a38746ce8d1d193a30745ce8b1d153a28744ce891d11 else 0x3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267644ec81d8f3b187628ec41d873b0a7610ec19d823b027600ebe9d7c3af675e8ebc9d783aea75d0eb89d6e3ada75b0eb59d6a3ad275a0eb39d663aca7590eb19d613ac07578eae9d5c)) else (if page < 38 then (if page < 37 then 0x3be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc87788ef09de03bbe7778eee9ddc3bb67768eec9dd83bae7754eea1dd33b9e7734ee61dcb3b947720ee39dc63b8a7710ee19dc23b8276fcedf1dbd3b7876ecedd1db93b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac else 0x3c88790cf211e3f3c7c78f4f1e1e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2d3c5878acf151e293c50789cf131e253c48788cf111e1c3c347860f0b1e143c267848f089e103c1e7838f069e0c3c167820f031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df5) else (if page < 39 then 0x3d0c7a14f419e823d027a00f3f9e7e3cf879ecf3d1e793cf079dcf3b1e753ce879ccf391e713ce079bcf371e6d3cd879acf351e693cd0799cf331e653cc8798cf311e613cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e553ca8794cf291e513ca0793cf271e4d3c98792cf251e493c90791cf231e45 else 0x3d9e7b38f669ecc3d967b28f649ec83d8e7b18f629ec43d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad0f599eb23d607abcf569eac3d547aa4f541ea73d4c7a94f521ea33d447a80f4f9e9e3d3a7a70f4d9e9a3d327a58f4a9e943d267a44f481e8f3d1c7a34f461e8b3d147a24f441e87))) else (if page < 44 then (if page < 42 then (if page < 41 then 0x3e527ca0f939f263e4a7c90f919f223e427c80f8f1f1d3e387c6cf8d1f193e307c40f859f0a3e127c20f829f043e067c08f801eff3df87bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87ba8f749ee83dce7b98f729ee03dbe7b78f6e9edc3db67b68f6c9ed83dae7b58f6a9ed43da67b48f689ed0 else 0x3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e827d00f9f9f3e3e7a7cf0f9d9f3a3e727ce0f9b9f363e6a7cd0f999f323e627cc0f979f2e3e5a7cb0f959f2a) else (if page < 43 then 0x3f587eacfd51fa93f507e9cfd31fa53f487e8cfd11fa13f407e7cfcf1f9d3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc09f803efe7df8fbe9f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b else 0x3fe07fbcff71fed3fd87facff51fe93fce7f98ff29fe43fc47f84ff01fde3fba7f70fed9fda3fb27f60feb9fd63faa7f50fe99fd23fa27f40fe79fce3f9a7f30fe59fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad)) else (if page < 46 then (if page < 45 then 0x407c80f501e203b407480e501c2037406c80d501a2033406280bd016a02b405280a1013a026404a8091011a020403e807900ea01c4036806500c2016402a80510092011401c8035006200b40148021003a006400a8011001a00240007ffcfff1ffd3ff87fecffd1ff93ff07fdcffb1ff53fe87fccff91ff1 else 0x41048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8191031a06240c2818102fa05e40ba817102da05940b0815d02b205540a8814d029205140a0813d027204d4098812d0242047408c8115022204340848105020203f) else (if page < 47 then 0x4188830d06120c1418082fd05f20bd417882ed05d20b9417082dd05b20b5416882cd05920b1416082bd05720ad415882ad05520a94150829d05320a54148828d05120a14140827d04f209c4136826904ca098412e825904aa09441268249048a090411e8235046208b411482250442087410c82150422083 else 0x42128421083a10642088409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d483a507420e741cc8391071a0e241c0837d06f20dd41b8836d06d20d941b0835d06b20d541a8834d06920d141a0833d06720cd4198832d06520c94190831d06320c5)))) else (if page < 56 then (if page < 52 then (if page < 50 then (if page < 49 then 0x4298852d0a521494290851d0a321454288850d0a12141428084f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118422e845908a211342248441087a10e421a8431085a10a else 0x433a86710cda19a433286610cba196432a86450c8218f431c86350c6218b4310861d0c321854308860d0c12181430085fd0bf217d42f885ed0bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16742c685890b0a15e42ba85710ada15a42b085590aa215342a485410a7a14d) else (if page < 51 then 0x43dc87b50f621eb43d487a50f421e743cc87950f221e343c487850f021df43bc87750ee21db43b487610eba1d643a687490e8a1cf439c87350e621cb439487210e3a1c6438887090e021bf437c86f50de21ba437086dd0daa1b4436286c10d7a1ad435286a10d3a1a6434a86910d1a1a2434286810cfa19e else 0x447688e911ca238446e88d911aa234446688c9118a230445e88b9116a22c445688a9114a228444e8899112a22444468889110a220443e887510da2194430885910aa21444268849108a210441e8839105a208440c88151022203440488050ffa1fe43fa87f10fda1fa43f287e10fba1f543e487c50f821ef)) else (if page < 54 then (if page < 53 then 0x450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d08999132a26444c68989130a26044be897912ea25c44b6896912ca25844ae895912aa25344a28941127a24e449a8931125a24a44928921123a246448a8909120a240447e88f911ea23c else 0x45888b0d16122c145808afd15ea2bc45768ae915ca2b8456e8ad915aa2b445668ac9158a2b0455e8ab9156a2ac45568aa9154a2a8454e8a9515222a345448a85150229f453c8a7514da29a45328a6114ba296452a8a51149a29245228a41147a28e451a8a31145a28a45128a21143228545088a0d1412281) else (if page < 55 then 0x460e8c19182a30446068c09180a30045fe8bf917ea2fc45f68be917ca2f845ee8bd917aa2f445e68bc5177a2ee45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c5 else 0x46b68d691aca35846ae8d491a8234e469a8d311a42347468c8d151a2234346848d051a0233f467c8cf519e233b46748ce119ba33346608cbd196a32c46568ca9194a328464e8c8d191232146408c7918ea31c46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308))) else (if page < 60 then (if page < 58 then (if page < 57 then 0x47588ead1d523a947508e9d1d323a547488e8d1d1239f473c8e751ce239b47348e651cc2397472a8e511c92390471c8e351c6238a470c8e151c2238247028e011bfa37e46fa8df11bda37a46f28ddd1bb237546e88dcd1b8a37046de8db91b6a36c46d68da91b4a36846ce8d991b2a36146c08d791aea35c else 0x47e48fc51f7a3ee47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b08f5d1eb23d547a88f4d1e923d147a08f391e6a3cc47968f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51d9a3b247608ebd1d723ad) else (if page < 59 then 0x486e90d921aa434486690c5218242f485c90b5216242b485490a52142427484c909521224234844908120f241d4838906d20d24194830905d20b24154828904d20924114820903d207240d4818902d20524094810901d203240448069009200a40047fe8ff91fea3fc47f48fe51fc23f747ec8fd51fa23f3 else 0x48fe91f923ea47a48f091dd23b247548e891cd239247148e091bd237246d48d891ad235246948d0919d233246548c89185230245f48ba917122da45a48b2916122ba45648aa9151229a45148a0913d227244d48989129224a448488e9119222a44448869109220a440487e90f921ea43c487690e921ca438)) else (if page < 62 then (if page < 61 then 0x49a49339266a4cc4992931d262a4c4498692f125da4ba497292e125b24b4496692c925824af495c92b525624ab495292a1253a4a6494a9291251a4a24942928124fa49e493a927124da49a4932925d24b24954928924d24924914920923d247248d4918922d24524894910921d24324854908920d2412481 else 0x4a5894ad29525294a50949d29325234a449485290251f4a3a947128da51a4a32946128ba5164a2a9451289a5114a209439286a50c4a14941d28325054a08940d281250149fe93f927ea4fc49f693e927c24f549e893c927824ef49dc93b1274a4e849ca9389270a4df49bc937526e24db49b4935d26b24d5) else (if page < 63 then 0x592cb29d5cdaedd5cc4c3dd854af7361fea5ad2fd2d885f0ec2056e6afc55e9cb4ad7b22c015078a1852c325854afe95f92bca5774adc95a92b125604ab495652ac25574aa495452a7a54a4a9295212a3a5434a8495052a0253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d else (if page < 64 then 0x614ca48d80aaeac6292b7454d5a79c5d5abc496eca8a95c84bb816282c536196aa29635a6104d3ca5d531aa9a15938c4cd7aeac9b5ca8b985586a849622cbeb5460a83d4fcc9d2d7c5b07b5ceab8153ee271d6228c3e57c7afca4e68bb095eda7994feab061827b09c6044b0a93f9a6d55826b10575a2c8b else 0x272a61bec295432a7ad)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9709 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9709)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 5, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4101) : wantedMask i=outRhs i := by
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
            · by_cases he63_64 : i<4096
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2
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
