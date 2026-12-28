import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4bc12e04b412c04a8129048810d042c10a0424108041810504000fa03e40f8034c0d203440cc032c0c602500930248091024008d0224088021c08601c006f01b806c01a40670190063017c05e015c0560154054014404f012c04a012404800bc02d00ac024006c01a00640180058014 else 0x7101c207041c006fc1be06f41bc06c81ad06941a4068c1a20660195064c1910634184060817305c816e05b016b05a81690598164057c15e05741570544150053c14d053014b0528148051814505101430508141050013f04f813d04f013b04e813904e013704d813504d013304c8130) else (if page < 3 then 0xa702980a582940a4c28d0a0827009bc26e09b026a09a0264098c262098425e096c25a0964258094c24e090823b08e823908e023408c81ff07f81fd07f01fa07e41f807d81f407cc1f207c41f007bc1ee07b41ec07ac1ea07941e4078c1e207841da07641d7072c1ca07241c8071c1c6 else 0xcf432f0c9c3250c5c3150c503130c183050c103030c083010c002fe0bf42fb0be82f90bdc2f50bd02df0b6c2d70b582d50b502d30b482d10b402cf0b382cc0b282c80b1c2c50b102c00afc2ba0ad82b40acc2b10ac02af0ab42ab0aa82a80a9c2a60a942a40a8c2a20a8029f0a7829d)) else (if page < 6 then (if page < 5 then 0x105840d103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fc83f10fc03eb0fa83e80f843df0f583d40f4c3d20f403cf0f243c30f083c10f003be0ef43bc0ee43b70ed839d0e643950e503790db836d0dac36a0da43680d9c3660d943630d8435f0d783500d3c34d0cfc33e else 0x13a04e413884d8132c4c913144c313004bd12ec4b912e04b512cc4b212c04ab12a84a8128049b1258493124448e1224488120c47e11f447c11ec47a11e447811d847511d047311c8451114044e113444c112c44a1124448111044010ec43a10e443810dc43510d043310bc42c10ac41b) else (if page < 7 then 0x164058e1634585160458015fc57a15e457815d857415ac56a153454c152c546150053f14f853d14f053b14e853914e053714b0527148c5221484520147c51e147451c14605171454514144c512144450f143050b14285091420507141450414084ff13f04fa13e44ee13b04eb13a84e9 else 0x194464d193064b192864919186451910642190464018c062f18a862918a0627189462318886211860617185460d181860218005fd17e85f917c85ee17b45ec17a85e917a05e417645d8174c5d1173c5ce17285c817085bb16d45b416cc5b216c45ac16a85a916a05a0165c5961650591))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1cf473b1ce87381cd47341cbc72c1ca87291ca07271c987251c907231c847201c7c71e1c7471c1c4c70a1c247031bc06ef1bb86ed1bac6ea1ba46e81b9c6e51b8c6cc1b146c31af86b51ad06b31ac86b11aa86a71a606951a3c6891a0c660197c65e196865919606571958654194c652 else 0x1fd47f41fcc7f11fbc7ee1fb07eb1fa87e61f887e11f707db1f607d71f587d51f507d21f447d01f387cc1f2c7ca1f207c71f187c51f107c31ef87bc1eec7ba1ee47b51ec87ac1e587941e447901e3c78b1e287891e207841e0877f1de07761dd07701db876a1d7c75e1d5474c1d28743) else (if page < 11 then 0x236c8da23648d8235c8d623548d4234c8d223408ce23348cb22ec8ba22d88ac22ac8aa22a48992254893224088f223888d223088b22288892220887220c87221bc86221848602154852214084f211883420ac82920a082720988252088821207c81720548041ff47fc1fe87f91fe07f7 else 0x267499c266c9962650993263c98e262097e25f497c25ec97325c897125c096f25b496c25ac96a259c96625949642584960257895b25689572554954254094d24f493924b891e247491c246c91a24649182458915245091324488fa23dc8f323c48f023bc8ee23b48ec23ac8e923a08e1)) else (if page < 14 then (if page < 13 then 0x2914a44290ca422904a4028fca3e28f4a3c28eca3a28e0a3728d8a3328c4a3028bca2e28b0a2a28a4a28289ca222884a0f2838a0d2830a0a2824a08281ca0628149fe27e49f427b49e527909e327889e127809df27789dd27709db27549d427349be26e49b626c89b026a89a9269499f else 0x2ab0aaa2aa0aa62a90aa22a80a9e2a70a9a2a60a962a50a922a40a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a08a812a00a7f29f8a7c29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672998a64298ca622980a5d2970a5b2968a512934a492920a47) else (if page < 15 then 0x2ed0bb22ec0bae2eb0baa2ea4ba82e9cba52e90ba22e80b9e2e70b9a2e60b962e50b922e40b8e2e30b8a2e20b862e10b802df8b7c2de8b782dd8b742dc8b702db8b6c2da8b662d90b622d84b5f2d74b5b2d60b562d50b522d40b4e2d30b4a2d18b442d08b402cf8ab62ad0ab22ac0aae else (if page < 16 then 0x3110c4230f8c3c30e8c3830d8c3430c8c3030b8c2b30a4c273094c233084c1f306cc193058c143048c103038c0c3028c063010bfe2ff0bfa2fe0bf62fd0bf22fc0bee2fb0bea2f98be42f88be02f78bdc2f68bd62f50bd22f40bce2f30bca2f20bc62f10bc22f00bbb2ee4bb72ed8bb5 else 0x43f90f543d10f243b90e943990e2436d0d1431d0bf42f90b842dd0b642c10af42b50aa42a50a642950a03278c9c3268c983258c923240c8c3228c883218c843208c8031f8c7c31e0c7631d0c7231c0c6c31a8c683198c643188c603178c5c3168c583158c543148c4e3130c4a3120c46))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x4a5928d4a252854a1128349f127849d127249c12684991261497d25849512504939244490924148ed23948e1226488921f4865214484120f482120147fd1fc47d91ee47b11df47751d1473d1c5470d1b846d51af4695197462517b45b115e453d14344ed1334499119443510c44190ff else 0x4dcd3724dc536a4d9d3664d953644d8935c4d613564d5134a4d253484d1933f4cf533b4ce53304cb932c4ca93224c8131f4c793184c593144c293084c192fc4bed2fa4be52ef4bad2e94ba12e54b752da4b652d54b512cb4b252c64b112c14ae52b74ad12b24a9d2a54a8d2a24a71298) else (if page < 20 then 0x524148d522948952214875215484520948151fd47a51e147751d947551d147351c947151c146f515544c512d44a5125448510943f50b942d50ad4285091423508941e507541c506d4165055410503540b501940550114034fd13f24fc13ed4ea13a44e713934e3538a4e0937f4df5374 else 0x53ed4fa53e54f853dd4f653d54f253c54f053bd4ee53a54e653914dc536d4d953354c753154c453054be52f54bc52ed4ba52e14b752d94b552d14b352c94b152c14af52b94ad52b14aa52a54a8529d4a652954a4528d4a252854a0527d49d527149b5269499526149752594955251493)) else (if page < 23 then (if page < 22 then 0x573d5cc572d5ca57255c556c5595564d58055e15675591563558955d55655565555552554554c552d54a5519544550153d54f153954e153754d553354c953154c152e54ad52a54a5528549d5265495524548d520547951d546d51a5465518544d512544550f5415504540d50254054fc else 0x5bc96f15bbd6ee5bb16ea5b956e15b796dc5b596d55b4d6d05b396cd5b196c05ae96b55acd6b05abd6a95aa16a75a996a55a916a05a7969d5a616925a3968c59b566a599d6575931645590963e58f563c58ed63458c962f58ad62a58a5622585d60f582d60958155ef57b95e6576d5d3) else (if page < 24 then 0x60218055fe57f85fdd7f15fc17ef5fb97e95f757d95f517cd5f217c75efd7bd5ef17b15ea57a85e957a25e617955e497915e3978b5e297845e0d77c5dd97755dd17705d957625d7575b5d657575d557525d3574b5d297395cbd7245c5970c5c217075c197015bfd6fe5bf16fb5bdd6f5 else 0x646191664519136449908641590163d98e4637d8d563518d263458d063358cc632d8c763118bb62e58b16289898625d895625188a620187c61bd86e61b586c61a58686195862617d85e617585b616585061298496111842610584060ed83a60e183660c582f60a98276095821607581c))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x696da5a6955a546949a4e6929a436901a3368a9a2968a1a21687da1e6861a106831a0b6815a0468099ff67f59fa67dd9f067b19e867919e267759d967619d767459c667019be66ed9b866c5999666197c65ed9756589960656d9546535947651993e64f593b64a9923648991f647591a else 0x6cd9b346ccdb306cbdb2e6ca5b286c91b236c89b216c71b1a6c59b146c45b0a6c25b086c1db056c0db026c05afc6be5af46bc1aef6bb9aed6ba9ae96b95ae46b85ad66b51ad26b41acf6b01aba6ac5aad6aadaa96a99aa46a79a9b6a69a986a5da966a51a906a35a8b69fda7669ada63) else (if page < 28 then 0x7119c427101c3e70f5c3b70e1c3770d9c3570d1c3370c5c2f70b9c2d70a1c24708dc227055c147045c0c702dc006ff1bfb6fe9bf86fc5be26f75bd76f59bcd6f31b9f6e51b8f6e21b856e0db726db9b616d71b5a6d61b576d59b546d35b4c6d29b496d21b476d19b426d05b3e6cf5b3b else 0x7359cd57351cd27345cd0733dcce7331cc4730dcbc72e9cb872d5cb472cdcb272c5cb072bdcae72b5cab7295ca27285ca07279c9d7271c957241c8e7225c887219c7f71f9c7871ddc7571c5c6f71adc697181c5e7175c5c716dc5a7165c587151c537149c51713dc4e7135c4b7129c47)) else (if page < 31 then (if page < 30 then 0x74edd3a74e5d3674d1d2e74b5d2c74add2a74a5d287499d25748dd227485d20747dd1e7475d1c746dd197461d177459d147449d117441d0f7439d0c742dd087419d057411d037405cff73f5cfb73e9cf873d9cf373c9cef73b9ced73b1ceb7399ce57391ce37389ce17381cdd7371cdb else 0x76e5db776d9db576cddb076b9dad76addaa76a5da77695da37679d9c766dd9a7665d987659d95764dd92763dd8e7635d8c7629d897621d857611d837605d7f75f9d7d75f1d7b75e9d7975e1d7575c9d6b759dd657591d63756dd5a755dd537549d4f7535d4c7529d447505d4074fdd3c) else (if page < 32 then 0x7881e1f7879e1d7869e19785de16784de10783de0e7835e0b7829e08781de067811e037809e017801dfe77f5df877dddf677d5df477c9df177bdded77b1dea77a1de77799de57791de27779ddd776ddd97761dd77755dd27745dd07739dcd7731dca7725dc276fddbe76f5dbc76eddba else (if page < 33 then 0x7a29e897a21e877a19e857a09e817a01e7f79f9e7d79f1e7b79e9e7979d9e7579d1e7379c9e7079b9e6c79ade6a79a1e677999e64798de62796de5a7961e557941e4e7929e49791de44790de427901e3e78f5e3b78e9e3978e1e3778d1e3278c5e3078bde2c78a9e267895e237889e21 else 0x7c89f057b55ebd7af1eba7ae1eb77ad1eb27ac1eae7ab5eac7aadeaa7aa5ea77a99ea47a85e9f7a79e9d7a6de987a5de967a55e907a3de8e7a31e8b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2146 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 34, refAt (2112+i.val)<7971 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2146) : refAt i<7971 := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := inPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := inPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := inPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := inPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := inPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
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
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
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
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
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
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := inPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := inPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := inPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2917, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2146) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2917, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72270622332100997 59744891404879978 73537169525246646 273110156667457578) (.w4 59605159051469182 59181924268443290 145453339090814286 268888165016080418)) (.seq (.w4 60307858544337222 172619101634237718 301996401527950626 89723690120055969) (.w4 47789377681821758 119705568472797222 59887303940186062 59463407835219618))) (.seq (.seq (.w4 145742858410074358 102677144138490226 186553336929519286 225535435170189474) (.w4 88039400629575810 65379591262670074 71430578336896358 294361448521597842)) (.seq (.w4 125609378756101710 118715849040404854 101966284117708106 59887050505259638) (.w4 59181924272506530 301253041331703842 212870895101349242 206675993348867974)))) (.seq (.seq (.seq (.w4 60168220650050878 301961500549777066 296894920903696766 60449884706381274) (.w4 149820749510280882 292811227318522666 241441043424649587 98032854153235682)) (.seq (.w4 191197717131233158 145595176104960390 59886006855867986 60026374971917986) (.w4 102677144138490102 186553336929519286 225535435170189474 200032362941587586))) (.seq (.seq (.w4 125753152786333738 246083976004962754 273104663403109754 59744891410390990) (.w4 60449884677677302 149820749510280882 213156115333190442 299708670017867042)) (.seq (.w4 173749365228376130 1483848129290622 119840387382051662 94794792488734198) (.seq (.w4 59181924296625414 60449884677677302 172619101637379762 212870895288913990) (.w4 268322904408263970 147006016882549062 292813550947475786 13866286901140851)))))) (.seq (.seq (.seq (.seq (.w4 20059247542338450 72771849752514 118009880996943562 220333259134930766) (.w4 213850800407387706 56796774224301558 123784812457559370 77203254880308526)) (.seq (.w4 94226860215174958 59887050508535814 59181924272506530 60307858544336346) (.w4 188100921103815958 191338351522813142 146580338335356842 178393101150921070))) (.seq (.seq (.w4 118296355272070246 299708670017868982 299845705208631362 301676108673781834) (.w4 1483848103731330 193165678471381838 207519503299971054 137859411514296434)) (.seq (.w4 125755472068673578 147143782225224058 147008400589659710 119700856901017930) (.w4 101966193728495566 59887303911606278 172619101637379746 146580338335356842)))) (.seq (.seq (.seq (.w4 183741125708423534 187114959880131694 186551151015957322 77238632624496966) (.w4 299879446385728349 56788244609433721 300687767849602326 286476438373343590)) (.seq (.w4 187256534864037838 118573578234827990 268888190787061638 146720672060214118) (.w4 213149281995006282 301112329754714438 101973370721210434 186553336928994982))) (.seq (.seq (.w4 273104706234290338 300870501692019530 116045427344873229 67768092367982678) (.w4 146584598918531218 301676516610478146 72277760783098222 189927063804906322)) (.seq (.w4 172619101570667702 296929851947163218 59886423436499069 118295552169806514) (.seq (.w4 173744533381256114 296889827209580274 119846469053094015 76921947367082890) (.w4 68049172007290518 133774661431007358 274938846343400886 211880518551539430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43276779816945210 288864938438755530 175855269168612210 177126871755461430) (.w4 187397276637533106 134898023022661354 173744533393575670 210939246628507378)) (.seq (.w4 7957047539336441 175859886469612830 134761864011256630 134620709874242862) (.w4 254919171647414402 120544319633556322 134761864011259854 134620709874242862))) (.seq (.seq (.w4 220572197922218114 267472453590256698 205126390369157334 103938756191782222) (.w4 96336638537174430 177126871674854190 134480492077192114 275075503398654794)) (.seq (.w4 129135581370844258 113084922570318070 76392047186873334 4574206788436121) (.w4 124482401054031918 103936965281777870 177405009555033286 190773777931636310)))) (.seq (.seq (.seq (.w4 292808452821290734 283348895914462938 173182768709567202 244110687535530723) (.w4 58763182214422366 286471821379048686 44834036208832254 129135040116362970)) (.seq (.w4 173744533393575670 278493365589315314 243127488013998125 106330670774945494) (.w4 186977215841240726 134195954726672994 211336262386462 278454470283822454))) (.seq (.seq (.w4 299704602494043470 44833276058209334 175716447387193098 225540567606828626) (.w4 190773778062447922 134616612512009966 275075503477170306 210939371031170810)) (.seq (.w4 119840391736397565 237637068066724714 231162791403785994 49470895915863390) (.seq (.w4 492604872663074 7955265290436610 58198750340382942 135327670217416246) (.w4 37374197796509546 273106376979582714 177827642822172622 134480492077192398)))))) (.seq (.seq (.seq (.seq (.w4 134342868439995210 17354291303616086 18512359208190398 7810932751664358) (.w4 274931574709616850 173042108605858390 134761864011259854 134620709874242862)) (.seq (.w4 274974928227999874 44826726253140657 79312350070246398 177405009542580262) (.w4 292808452821290734 296889814148779250 244814688592364795 134196874014563770))) (.seq (.seq (.w4 7534835088432562 70375227725398 1618620707176594 124491115283547182) (.w4 186552907473421562 177126871755461430 134761864011256754 134620709874242862)) (.seq (.w4 275075146994884738 296889831487901402 25832254872393579 122660179343510874) (.seq (.w4 77337137559312430 99153686086354606 173042435075804394 192042167800763310) (.w4 57632948777848538 37510640459776618 190773778093248254 292808452821290734))))) (.seq (.seq (.seq (.w4 275079755442888950 77337137692183299 244815848367785646 177126300326234802) (.w4 123498843867026354 48209919328849290 190773778163633930 292808452821290734)) (.seq (.w4 92537532687818998 68049949412100466 28081224383666902 212817784020402) (.w4 48626299068678146 186550566868815262 122093711946093490 31034087464701658))) (.seq (.seq (.w4 134342675061343846 135466268676260906 173744533393575670 73403660683513586) (.w4 220151643294211666 267475691877500478 173464321071843758 187397276633338694)) (.seq (.w4 173744533393575670 296889672590757618 3025905395993007 279859156419153362) (.seq (.w4 135039378886296618 274934765988812650 134480492077188442 31041551987184458) (.w4 196448010 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2146,5132006765310989375847531688468499),(2130,145079990697829905299153055),(2109,10871898131),(542,42540184510200241987397622453320843308),(184,84629271921974780071452691),(1954,1008911880116502547),(1953,702597279017861139),(318,5132046384830235372413589983043603),(1902,23112626434516358627593448184691707284458400989228),(1498,5152358495021856372769209635307539)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 296889831428267981 45952390038722411 775402709128082 280841883506245634) (.w4 175855625802419974 134761864011256630 134620709874242862 296889672443175042)) (.seq (.w4 63967063270528875 243126977078036438 93523031081294462 109988166124373654) (.w4 101826688918555358 44832223920724650 119702596222912550 191760654186258382))) (.seq (.seq (.w4 134480526489097150 129135581370848074 123787681498074842 274969383559301910) (.w4 4574206788436121 3027004904906590 286479547881824266 173744533393575670)) (.seq (.w4 129130745384996594 274972304138903798 115764321590775549 101825752702192922) (.w4 48069104381134850 176277378593785742 41589274550797458 7390957964171946)))) (.seq (.seq (.seq (.w4 135327670217412050 210898903817199238 173042108750695822 273104719122076542) (.w4 191760654169350094 134761864027902910 134620709874242862 275115665721204866)) (.seq (.w4 42573878377907281 33989295331410870 134339788986585978 190773778022466598) (.w4 296889839983595246 15692763640995970 205556080535212910 42579771242120382))) (.seq (.seq (.w4 13581719561241802 288864642051674934 134760261864326182 134620709874242862) (.w4 134338015021179010 245904877097001206 25827324243936334 134060285320169766)) (.seq (.w4 273106381272187274 187397384011456462 173744533393575670 123224731561299698) (.seq (.w4 112241456340049019 79731453004946102 244816939078585070 82826952009391226) (.w4 59885766340054150 85782121285355166 87328215046621570 46092006440241026)))))) (.seq (.seq (.seq (.seq (.w4 55663371119038182 56090295250654098 14426204630353314 133771624818999298) (.w4 273106376976700294 177405013753924938 187397276642251702 31034087334682250)) (.seq (.w4 40752318424358862 134480492077190906 135468768346837834 236089096334582006) (.w4 253258413927894406 45673410413664482 135046208137396842 42575785540126410))) (.seq (.seq (.w4 173042108604549142 190916267896806994 118575433651262794 286472628699602570) (.w4 134898126016421906 173744533393575670 296889865864285938 42719172806870203)) (.seq (.w4 288582312484216870 37367046591024594 135461303693942802 134480492077195214) (.w4 296894667490399050 18088364518580243 72492717244802 15558212043611238)))) (.seq (.seq (.seq (.w4 67772876771885850 97326018597165878 59324929478560430 101686578474976926) (.w4 270292322933476174 186552907491118322 173042039936584994 225537093006332802)) (.seq (.w4 177827668607701842 134761864028034382 108023497817001258 240451835040963198) (.w4 273109490735188730 134620709874242862 296889831251452034 123503572480663502))) (.seq (.seq (.w4 87328090413402482 134202182411552642 57633146325770498 177400246273511166) (.w4 134757616301052854 244957698154890098 240451835052890114 288865926210849530)) (.seq (.w4 286474810671308426 134620709874242862 296891326050934914 224829351009750119) (.seq (.w4 188517940847903866 48626303553699846 57633146200198558 135046671780356202) (.w4 133773677994378954 172901272331947110 192182445729190778 135461303678734058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122095593101926350 190916255012559534 240451835025626446 173744533341932282) (.w4 73122185706802930 111718716022267922 255233841128472717 187397276633338758)) (.seq (.w4 134757294270775382 134620709874242862 208757932596863106 33396831510793458) (.w4 80010312465190234 117869156249829390 279857889315722774 224832258722438942))) (.seq (.seq (.w4 37656329903213006 111678996177289302 80434728133400578 240451835025623126) (.w4 31041431670819578 119705568356402522 177123538777219022 192042167809151922)) (.seq (.w4 173744533393575670 275075520809471730 255060330042560262 74809042553995998) (.w4 134200447283299998 273102116401253722 190916267896804270 173744533394756542)))) (.seq (.seq (.seq (.w4 134334575005470450 38885056838050038 256354642869813958 175153746363880702) (.w4 17382112765215302 33989295331409934 71208453210626 15558212178092150)) (.seq (.w4 172760633629934362 175434560058889026 174027313974154110 134898023076926798) (.w4 275080236526149486 134480492077194834 21049190313956170 286480217905893082))) (.seq (.seq (.w4 244820564243291247 93804475984845438 86203547771930294 90430942371842442) (.w4 190775092366870402 58618630869785051 27936866305384566 134761864011255514)) (.seq (.w4 123787260460864814 288870800997679970 173744533472087814 118298193619390194) (.seq (.w4 293130064230686670 198234093188220085 43137537008146118 241260810352133062) (.w4 42715805661726382 224128051712034594 44126582088473098 174027185177428538)))))) (.seq (.seq (.seq (.seq (.w4 177827668607702358 134757285524477134 232854269763589422 72835255931178274) (.w4 283097574607619786 135038283918413246 134478800007535182 273110031958348618)) (.seq (.w4 134342675206053514 25685778166554870 198234093332399286 49048584533513926) (.w4 33989295331411202 21745400149245954 175436509938124422 191900876264510334))) (.seq (.seq (.w4 283097574587700430 30475488182603198 135327910690885350 134620709874245258) (.w4 286474767721635970 236975690564177642 44128166903747473 286476438373335610)) (.seq (.w4 190773778071360338 292808452821290734 98453235807002870 72692723120281086) (.w4 291963800167712918 4574103772790810 133632038342295694 115056068634937538)))) (.seq (.seq (.seq (.w4 177123397012100278 118576760808346546 118298193563553510 124482400874335558) (.w4 134480492077195214 296894667490399050 20759842583250963 282813376785356486)) (.seq (.w4 134898022970101502 134194125122510702 275075550870575578 293089919156428370) (.w4 236935360547594250 134480492077195214 296894667490399050 117869998264059923))) (.seq (.seq (.w4 5280943615051422 115056068564162350 47785756868936942 3028074464609622) (.w4 88320004636352522 134898023175359814 135327910589308782 286479492092466054)) (.seq (.w4 190773778071360338 292808452821290734 251964105278431478 33574908288370182) (.seq (.w4 187397276501083734 173744533393575670 286471799917580018 288872755207930690) (.w4 43704760637497551 34551055539312462 34588013763560390 0))))))))
def a1 : List (Nat × Nat) := [(1954,105563585511443),(2107,33247747651864965561868305),(1597,149916136770213681877819565),(1472,6491004975544753777015623302512659),(1654,5172640908253687594252118372098194),(417,1272635608133072324958739390478),(2052,105561438027795),(2099,864760950463660051),(245,647090147754422799806056527505114990986412403650509142535487510298656)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173042108531147733 190773778071360338 292808452821290734 134334828402639446) (.w4 20443175940858102 118014326098822530 134195374857192182 97183004646509718)) (.seq (.w4 93523031049575038 67768092143323718 242986381149805370 238060508940146490) (.w4 296608055675257814 118717433856070466 173744533393579602 123646278306434802))) (.seq (.seq (.w4 134334828402639446 296894749095567378 99859635746082214 207243435637938798) (.w4 43418561015127106 44404041228550162 188237857582551954 175855243421748642)) (.seq (.w4 174030647011644214 134480492077192398 134342868439995210 135468648077532810) (.w4 34377355526611150 244673147901511042 135039391795446826 134480492077189142)))) (.seq (.seq (.seq (.w4 21049190313956170 296889831259185102 202455001309356050 53695021971735986) (.w4 43137687331865782 123643744181748678 109705767717110358 135463928014636702)) (.seq (.w4 72832580249919694 37374137720184782 173744533393575670 58203887239758942) (.w4 296889831500877562 42432376402381871 135179150022869174 282398809262066706))) (.seq (.seq (.w4 123505149928999714 44126582079298466 39337904066461698 173042108620145702) (.w4 187397276637533106 120691211862740726 275073484750917346 237637068113381378)) (.seq (.w4 177830833946955494 134342675108922210 134620709874242866 72171481814737026) (.seq (.w4 72131010169214781 237637068101459594 177830833946955494 134342675108922210) (.w4 134620709874242866 72171481814737026 34411954630886321 494232636949910)))))) (.seq (.seq (.seq (.seq (.w4 49475650443608070 248331777294271862 296043078464379690 172760633584979710) (.w4 174027262486450998 173744533393575670 46663219815321018 133771878455119602)) (.seq (.w4 72171962851069674 109712639714334525 633320885388270 248051186919473158) (.w4 188940664544235262 72133707345626446 134200447254596430 295482490775864162))) (.seq (.seq (.w4 175855574085993282 174030647011644214 134761864014796082 134620709874242862) (.w4 275080481349116034 113084922589585426 288588638921623338 134483412783795534)) (.seq (.w4 296894667490399050 72875851991162506 236652056017307789 79344407708898742) (.w4 295901589345081493 1055683665657982 101121712986816543 78885636517333074)))) (.seq (.seq (.seq (.w4 13864182473232130 253539175882100106 1055533328827962 79309373589619758) (.w4 177123538717971246 192042159227344214 134055054081198110 238064937023244798)) (.seq (.w4 190773777949991114 87048200404796274 177545755641716362 295200977144454738) (.w4 292808452821290762 296894474360524522 189081535030399919 34412014614414262))) (.seq (.seq (.w4 70383795242554 37514007493019006 134054680469114622 85500620567416246) (.w4 238059525365898034 57078060497047270 119705568356402034 134761563366694862)) (.seq (.w4 134620709874242862 275080481349116034 75194422604013586 210340768489605982) (.seq (.w4 273104753586930274 134620709874245582 275080481349116034 33989126982574286) (.w4 134202027773329410 134761864011259854 134620709874242862 288872755207938178))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76774633165135882 283236542624505962 79311280668214934 225540159554521610) (.w4 191760692827198378 173744533393575670 119564891144130290 134898658826330318)) (.seq (.w4 76816544628547602 76776395177526049 134342675166725750 71390868279992566) (.w4 195562499018656918 64811539748035198 60168100299999950 102108176913860254))) (.seq (.seq (.w4 101121953501350734 73116172587703034 186551292523122062 118717339344638850) (.w4 192185782866615890 134480526489097546 296894667490399050 295487172337540746)) (.seq (.w4 236231471511406199 134899229885536518 236796530250024598 36525052653799946) (.w4 49187754327875618 37514007480698226 58199072731759906 225540567749694390)))) (.seq (.seq (.seq (.w4 190773778071360338 292808452821290734 123646278310235882 288591237267791890) (.w4 135461608636719115 286479964422604110 173744533393575670 288626464750898930)) (.seq (.w4 46091529624949649 39486003288932562 174027185177429030 134480492077192398) (.w4 134619348246139722 61687343161090294 298576868812457638 21181629916061506))) (.seq (.seq (.w4 286479492105047374 292808452821290734 58239196165120010 108160017735158765) (.w4 79874965002847926 192042124867608870 245101664316525990 31745140644318602)) (.seq (.w4 3027005179632726 240311037393440210 183314231626239222 177827668607702098) (.seq (.w4 286475291498190158 173744533393575670 238059705946148594 288591280230703422) (.w4 56232461746282066 277329635500294354 129126703602274054 174030646918845242)))))) (.seq (.seq (.seq (.seq (.w4 134480492077192398 133779918486573898 107419665306423050 59887093486786562) (.w4 119838609399416914 183034698067807562 134480530784064842 296894667490399050)) (.seq (.w4 216246429187542438 106788321044270042 641008871212053 134756761447235590) (.w4 134620709874242862 91799307337539714 254812483389295798 288591280360460006))) (.seq (.seq (.w4 31736778399320451 244816462424246658 60448733466008342 273104701852945370) (.w4 192182626124893514 286472628752422218 37374610097510230 134480492077188230)) (.seq (.w4 135468768346837834 289575170240651510 40746782202331222 286475291498185766) (.seq (.w4 173744533393575670 107497317237591794 254809021595459821 59324109258950878) (.w4 244956718870890166 210194718287928130 149818666447998198 183314231706850090))))) (.seq (.seq (.seq (.w4 177827668607702098 48211396770993486 190773778163633930 292808452821290734) (.w4 56232461887840502 280707953567007946 286472400976938578 190773778071360338)) (.seq (.w4 292808452821290734 102114162896249078 216249126326340278 104923051107227442) (.w4 238061041503372974 58201366094613486 119705568340414218 182612485545992142))) (.seq (.seq (.w4 173744533393577042 133779789784878834 492745545982198 7811022980586582) (.w4 28649190902533586 245096223733913454 240312377589171886 299426271481629462)) (.seq (.w4 273104706247265878 191760654217322446 190773778075554750 292808452821290734) (.seq (.w4 58198488616996570 252421319547002890 17354531710896814 46100579122086630) (.w4 18233195045127510 70375227720970 1767007532286098 276267094))))))))
def a2 : List (Nat × Nat) := [(563,4888575754060060664973223991058568),(2050,12885164051),(2127,702614871203905555),(758,756830524480361057207658662377569960460462),(725,11196523999664150215567504074489952),(413,1144046808046239763),(1706,9335137963375698640915),(2010,10993697431072728133789725444251794),(2107,788649202435463141543341214755762524667757913587276632491970456084497)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 91553535185330413 282954539342700890 134900977874698682 72981027120945626) (.w4 118295225650322090 183317461534708534 190773778071360338 292808452821290734)) (.seq (.w4 123787681366609258 58198488594844150 60172716452716554 238061260546705630) (.w4 273104706352389938 134480492077193482 133779918486573898 288583995949523190))) (.seq (.seq (.w4 65487169398312378 118295148292409690 134480496407416994 296894667490399050) (.w4 49610678761136138 13300231689273870 71567553426293330 134197281871299002)) (.seq (.w4 86626593632885766 66078460633353570 198371326215130458 173179917042260750) (.w4 286474780513864994 173744533381519626 58198488424058218 134622737017015738)))) (.seq (.seq (.seq (.w4 72981448070340738 243871690032488686 212221011239181 37367003839398034) (.w4 190773778163630166 292808452821290734 48062974560542966 44122459112018834)) (.seq (.w4 99853254464963742 236375876634738690 21188428768418902 243831497476997170) (.w4 240177575632373786 173042108548713918 273104719122076542 134761864011259854))) (.seq (.seq (.w4 134620709874242862 133779789624713346 110556372042227958 7782823347030434) (.w4 28647451440775182 198095090943721914 101684654310623622 121813624172514126)) (.seq (.w4 238066057998568698 175855432611332150 172619101570667702 177827668607704658) (.seq (.w4 47789184301602126 301815673432376362 135041724095860470 134620709873583734) (.w4 85823744024977538 45247512724833105 45388757157216750 230457639329534834)))))) (.seq (.seq (.seq (.seq (.w4 48632509591258486 57492357076949906 172759383944397958 120828852672729982) (.w4 46514884554726074 288584837737155882 190773778177920774 133772758776483566)) (.seq (.w4 286480093352104778 188805281670209782 27514194024930002 123498114561409774) (.w4 104219535600851390 59324053345080830 101826675994986142 244956615805832022))) (.seq (.seq (.w4 88032216055486334 175860702383376774 173604985543660726 225540159634215074) (.w4 177827642830165082 47787724106962126 173744533393575670 58199072499376078)) (.seq (.w4 296889814324678386 59328271167034439 245377647140735958 238066058023078742) (.w4 118293799874002998 190917285905894730 190773777931768766 135039039725440750)))) (.seq (.seq (.seq (.w4 133779918486570614 135463352522050038 299462997954991174 13301473144799733) (.w4 83531786126164774 240736831964383546 134898658683323690 232854269749698414)) (.seq (.w4 120825932191043290 59605133305515734 134620709874245482 72975997904951562) (.w4 273103834474023366 182611025173089486 24391410534522890 19774345129952642))) (.seq (.seq (.w4 283097548812124554 242563859476057434 134195014079941174 72975074431147882) (.w4 173322346628063550 225535478120779042 47787723962781034 190773777951035134)) (.seq (.w4 292808452821290734 182611025130627022 299462997932843254 19634488104125341) (.seq (.w4 189088411285525918 230458730265640962 48632509809624434 122090971645548102) (.w4 119700856812278662 240735161235739474 134757289975809358 46519042163807534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292808452713680638 182611025130622682 299427813560754422 176279040704027659) (.w4 18508339118277102 123497955658760206 28788098576353994 93803355019608506)) (.seq (.w4 101825640943131718 102108133962090158 238064937036614882 123646346821180426) (.w4 182611025130627390 240732932008117546 175855574120599294 173042039936584994))) (.seq (.seq (.w4 225540567749694338 191901417427506266 134480492077192398 296894667490399050) (.w4 103936964221050890 87894210126351606 74805426138811275 236511761067477118)) (.seq (.w4 3029453080825298 43567094098493454 57499851994891538 119560222278747270) (.w4 103938756206463426 177408411026919174 134764887551054762 134620709874242862)))) (.seq (.seq (.seq (.w4 39521110209536130 286474814732050241 292808452821290734 83952700331630838) (.w4 135180202378463810 267477994068312874 121808521703000886 117869439908773890)) (.seq (.w4 63967523034434842 120828998640928966 129132467519685674 190916255012559534) (.w4 73543508955174222 77340942912261446 102106883970237030 273107979060317434))) (.seq (.seq (.w4 133774154640854306 134620709874245642 296891137067131010 133630247395564207) (.w4 76490964580892814 124488834655911982 119562189366565550 286472628608502210)) (.seq (.w4 77339190661418742 60167567657076446 225539090135452502 103938756281704018) (.seq (.w4 173744533484670682 177123543174156018 121816891544805622 124485411565669174) (.w4 89162904962664086 267756814729940710 39484130489339130 225540159647190614)))))) (.seq (.seq (.seq (.seq (.w4 87894210231342410 135322267012760618 177123543170223834 173744533393575670) (.w4 296889865864285938 253258504197538915 122091014594830142 177402776031003690)) (.seq (.w4 3029989950559146 87891766438333906 286479964502298374 173744533393575670) (.w4 281448852844777202 20056438781318033 31739900879372290 198090083124185018))) (.seq (.seq (.w4 101684654310623178 211606289224895310 3026524129139310 118573561102011858) (.w4 186552907502781538 172619101621652770 174030647011642670 120828852667618610)) (.seq (.w4 103938756206463426 177408411026919174 134480492077192106 296894667490399050) (.w4 59886612436517987 21607003430914082 120831876270588526 133774154640853442)))) (.seq (.seq (.seq (.w4 292808452821290734 273103834360124338 296889861333388494 109989822872395786) (.w4 114355254690257662 60167086690208726 91974764076795550 172619101570667702)) (.seq (.w4 190917285905894730 133774154692760510 292808452821290734 89723926415217586) (.w4 135320299899395666 91518042806493430 110025218819426502 7811070190616729))) (.seq (.seq (.w4 37510481541136430 177123542998257406 109990146051080814 39479603632737458) (.w4 288586302365043138 190773778163637842 292808452821290734 235246591477129462)) (.seq (.w4 41869589742690166 279865332490241658 37511825765367962 177402776031003982) (.seq (.w4 124482400812471210 190773778163633206 292808452821290734 281266097504062810) (.w4 115338059061201346 5457067611197190 0 0))))))))
def a3 : List (Nat × Nat) := [(1647,133595638106312254655062175),(950,11542986771),(738,76473450326598462888820900),(280,139646298488851),(155,68173009518611),(812,246848682197011),(781,1109271653573455062323587965073),(1998,702629718100541459),(38,5537729229554622844972182446276627)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273102300975399065 121956761384886282 234965362367993670 175288569782278686) (.w4 243124176494329982 133633490142694586 282960122799916702 119700844028168218)) (.seq (.w4 37510228053924106 177402776031003982 124482400812471210 89723668658719798) (.w4 133775112374649954 134764887760510986 134620709874242862 289112669011255426))) (.seq (.seq (.w4 101686088829704958 99856364206622382 115337054135978026 103935840004016630) (.w4 119705568340414214 177405009498283982 190775092335416626 134620709874242894)) (.seq (.w4 133779789788684418 71753913241351 52426031089648158 230466650204079386) (.w4 40744703375253290 48206719543477286 134480492077195214 296894667490399050)))) (.seq (.seq (.seq (.w4 96619406327848747 79168417154533046 96657330788570442 77056968402733173) (.w4 117873348126770846 240030198134414902 123641532260094890 135038764754210566)) (.seq (.w4 135468399075986106 183316164456550106 273109838670928138 134480492077190434) (.w4 296894667490399050 15981055889809707 45393219489957126 253257112618468582))) (.seq (.seq (.w4 3031927164044658 56796692735401806 96620406811985186 135461303829731950) (.w4 273106376925975430 183317461534707018 134761864011256914 134620709874242862)) (.seq (.w4 133779789788684418 52707569317809926 45395620492018122 122793460862485734) (.seq (.w4 208784289573177754 77057075793823870 64530120593835702 117872983157711142) (.w4 175858816886971958 183319321243095862 187397276637402026 190773777931636038)))))) (.seq (.seq (.seq (.seq (.w4 135320295658819310 122943132034338546 183032640636258506 67767279436013578) (.w4 71993270695304250 60167086690207490 91974764076795550 281969784942168618)) (.seq (.w4 79168374276165074 172619101570667702 225540567606824238 134480492117300530) (.w4 296894667490399050 89724278562164074 183354570039694418 77056968402733173))) (.seq (.seq (.w4 117873348126770846 240030021994094406 288587633843838546 37369576411696454) (.w4 173744533393575670 183314699646993502 135328031009607410 254244340807144371)) (.seq (.w4 186549458584933886 118717339344637218 89725575695502666 121957368111895634) (.w4 288590876424477726 46234032566373818 183314699648438022 286476571469480022)))) (.seq (.seq (.seq (.w4 134480492077188134 292813404882146122 104504794478315547 117869873493379210) (.w4 281976214508216178 135039387621199314 190773778010543194 292808452821290734)) (.seq (.w4 133774631525228790 124450773852687802 87752141386096934 134758561104599206) (.w4 135323177532593454 60168572719663606 92397771235330902 99856334017332918))) (.seq (.seq (.w4 173744533394625866 273103340546625266 238063047426772194 272083570359209286) (.w4 79031635351899414 182046121120307878 135045039667874982 106612154337528386)) (.seq (.w4 60449575249970946 242986394034701998 99856789282818902 89723797622949930) (.seq (.w4 135322868352880062 191899678072442586 173744533394494766 292811227484851954) (.w4 273104719225228618 172619101570667702 144467321828449875 128959467439594742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 292847863289151810 292808379654016621 11333337712664146 268284946641653762) (.w4 130256524818063258 291788102809490630 134475016111458026 296894066194977610)) (.seq (.w4 144326640174534391 15557433745579602 129550329086288042 12596351199415902) (.w4 44402688332471890 173042108608615314 32164457349485774 65375164075674946))) (.seq (.seq (.w4 140387721458026462 120542532829646814 10914424624582190 293793756813659198) (.w4 264942520294510190 44402688332464346 173182846157394834 273104723414553410)) (.seq (.w4 59744891415890314 122936002167375742 177827316355244278 190912234813590198) (.w4 191056571599359386 60307858544335114 172619101634237718 288587530709568802)))) (.seq (.seq (.seq (.w4 11333346272842682 64250320845606922 190776367936116926 134762010043553098) (.w4 59885775087013170 149820749510280866 264977111936209706 237359372773301505)) (.seq (.w4 95495825539668418 15559142998378190 53270851068298798 222717627225670202) (.w4 135359641959469962 227502968118117133 122516349678191034 175860384613734810))) (.seq (.seq (.w4 173042018461881154 68477122579600250 96477371536967686 186553336929257134) (.w4 118574944020140194 291436588731404338 194712013813652437 70980826629690)) (.seq (.w4 135324465912152130 31041509022048214 172900469107917958 187395584365106050) (.seq (.w4 132367810660204902 78606141523165482 94086032562523866 146159049284323022) (.w4 273101454902366242 60307858544332850 59744891375651834 186553336928470678)))))) (.seq (.seq (.seq (.seq (.w4 187114100849184930 290135823544131675 145314371133579230 186553336928732830) (.w4 121389693787246754 291437864306937906 26811107910025989 120401395907892638)) (.seq (.w4 135354921685029698 25122429811622285 207945993449573690 211881106910282510) (.w4 175855166058988314 173042039936586542 31033258534309170 20619379961004451))) (.seq (.seq (.w4 230601976181621782 87328090688652282 14711433641396098 139401124358456178) (.w4 186552005471444674 72270789837524274 118574939620050598 11751964813366478)) (.seq (.w4 273105496357277362 264663948615422802 172619101573421078 92677450761177678) (.seq (.w4 145878111144707734 60026374971921606 274512724147670306 25409813831585214) (.w4 71775539888862 30470141027885174 143060509719855702 300123323245732026))))) (.seq (.seq (.seq (.w4 121250657161910294 10485301635522650 230180562527391802 175857210623200634) (.w4 118858089740047170 59181924268449362 189927055214709326 118295126879573174)) (.seq (.w4 230219431963594014 178110539357558769 224273148539506382 59744891403050578) (.w4 172619101634237718 62284843977641250 15552309840416806 157558364978873114))) (.seq (.seq (.w4 158264088247996806 158686283560194398 159530691285291342 160656578308149566) (.w4 162063944603078966 163049098432549166 164456464727216422 166004564215664922)) (.seq (.w4 166848976262074642 167834121501479170 168959991344599270 170508095127621850) (.seq (.w4 151227484424966354 46936014907835698 351923203277950 164882044335624762) (.w4 122514829185719462 175716052215338058 140611778 0))))))))
def a4 : List (Nat × Nat) := [(686,23204037210868192328056352722463822510111816040544),(1940,262163),(2035,62266763971532215231807507),(2080,711654509541597203),(2109,864778000343506963),(956,7379562406380692897811),(955,596736066298014941683952877587),(957,596747552310813417175853572115),(2050,7527136358970369343507),(1882,4888536135444925849347050015825939),(950,404121284615029381662408293008710326166118405575483537),(961,272366455975014401561438871566),(104,7012821398645101197636570517547568547718590358588919070562247883811348496),(1950,2843679890709120102399787229774623802904657939),(1635,40047050330362285878539601761073225747),(2070,328064106469825109059316135935250201296915),(1980,596747551093251704231773667347),(1072,142909984302072890112746911015482600508838089476095505345283734551920664006056097986332030049393783568893319984129515100144524705588701613068598066102276)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150101116349124789 150805894711677742 96480829073462066 118295655076923054) (.w4 178108263113233610 178249335590163322 194152598763147750 149820749545149198)) (.seq (.w4 208190850772177706 120546162049614558 69598233620717650 179934947090964550) (.w4 65377217088263662 173319164188233670 59463408003124530 161922098977245134))) (.seq (.seq (.w4 93946184256656598 59744891403045630 172619101634237718 136308765136981282) (.w4 290135823544127975 139686877215399902 133774639919597786 128144650778118766)) (.seq (.w4 59327789989957734 64670690578466450 59744891415890546 189927080985299814) (.w4 118295126879573174 61294090573647134 203861922126139879 74717510829890)))) (.seq (.seq (.seq (.w4 99015740341163894 149115541502102406 212871114224900382 203721171632201842) (.w4 62282658835144602 95492256457495870 64677210394006474 61011524471426194)) (.seq (.w4 82967010740864662 186553336929519286 118152731555074210 161258483641027882) (.w4 213577507419265945 191336367146208186 120262229533231758 141937435706726174))) (.seq (.seq (.w4 234405848384085410 40470688926993802 44121213336880338 268040063626183918) (.w4 122515194278911150 118858171346129982 59744891403177106 59181924268443518)) (.seq (.w4 172619101634237718 147000626573937954 273101454902497346 255935453142945566) (.seq (.w4 71707930073828710 180361596148582278 136164192401559422 128002646270744586) (.w4 225536032146788418 11760473267048934 273104723265126698 107877258416948886)))))) (.seq (.seq (.seq (.seq (.w4 102669821024602118 186553336929519286 122093381229023394 230184247591505182) (.w4 237497348626354663 207381115298452422 172901276667023366 189927063804906098)) (.seq (.w4 118295126879573174 207940456312708458 175855166070522298 31037897006322498) (.w4 67627028457232151 146300130525484039 189790007180990230 118858626695238666))) (.seq (.seq (.w4 59744891380899410 189927046624512586 118295126879573174 145456654700842358) (.w4 19882682601508730 3876635349418082 351846066750018 275360766517903754)) (.seq (.w4 71426270465036222 206676057582143478 22029671199872062 62282946531106418) (.w4 191335516792753714 145452514201244986 225536225411665978 230181082203099978)))) (.seq (.seq (.seq (.w4 273104723414422318 107877258416948886 102669821024602118 60168220528150198) (.w4 149820749510280874 118574939674579754 493420016016746 27936866244297466)) (.seq (.w4 173604985594252638 108445631997121330 87336581668080758 67766047895261158) (.w4 247636503610199934 110270826552303194 293654488212111694 257202164586713170))) (.seq (.seq (.w4 273106449991406470 59887093493073870 59181924283254434 191762913270500774) (.w4 177827316355241298 190912234813590198 191056571599359386 102675022339709194)) (.seq (.w4 186553336929519286 293687563906257058 273420154339662469 120401773853475577) (.seq (.w4 133493525675843754 12601303211511450 352679346372906 175857210613105902) (.w4 71004104329892662 229763053105776694 271841749591726254 173042014116840050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97469045180797826 74100093708076926 180220214500595030 60026374971921342) (.w4 273386756694545714 225537655673263198 60307858544333754 189927063804906490)) (.seq (.w4 118295126879573174 138979019351953171 66922713735825210 127446130200481114) (.w4 28930524025492931 112064483292417378 277748098503351018 30614645127055170))) (.seq (.seq (.w4 195979209734030190 127441981281996562 113225454972374322 59181924283254654) (.w4 191901430260763934 273390583483403326 191056571599358842 107877125274143590)) (.seq (.w4 180216421921392294 96480970873836478 186553336929257134 190914013034778786) (.w4 27936866057359123 161255275286826334 112100834812435177 128849566569668770)))) (.seq (.seq (.seq (.w4 113225454868177066 59324164964681382 11751964787672722 44402688339025490) (.w4 173042108669039506 293937642615643763 142780847024578262 30752071186059262)) (.seq (.w4 70306709928215410 67485448935771282 118573140028361742 71004328532811479) (.w4 135607581842281906 119838626570246790 97469045180797826 59181924251666302))) (.seq (.seq (.w4 192042159227734074 60168220637598722 183459659222943402 177687961911628738) (.w4 107877125274143590 186553336928994982 127300668298170530 137430906978599523)) (.seq (.w4 66922713735825210 127305392712125786 27804624117203643 21463216477375842) (.seq (.w4 274231228869189802 291399037792886486 98453885462322778 59887093453098046) (.w4 59181924244981410 191901430397078826 60168220637598722 10485327459845802)))))) (.seq (.seq (.seq (.seq (.w4 44121205001224526 14567685107286990 187397345232879622 173042108767998802) (.w4 191056571599359386 102675022339709194 186553336929519286 291435764092571810)) (.seq (.w4 108833628451184237 105067533982305710 149682022118525450 161219184789097558) (.w4 59887303908330802 60307858550359714 60168220582155266 352679103760042))) (.seq (.seq (.w4 175857210613105902 10489012478087990 229375256042081866 149678672050330437) (.w4 140111168335840106 138559985096531566 72272327641730766 180222439170573990)) (.seq (.w4 60026374971921342 191056571599361330 102675022339709194 186553336929519286) (.seq (.w4 174025514432139426 273101454793056410 112241456461422683 143343797190855794) (.w4 189788765821802262 274089623770565498 147710477401393030 291406103011200850))))) (.seq (.seq (.seq (.w4 172760633527566670 70306709981041462 59744891415891090 118573140028361742) (.w4 180218045541064042 60026374971921342 177968152629286194 230181584811398454)) (.seq (.w4 189927080985299814 118295126879573174 240986658513425234 132223177402942362) (.w4 273104723414946622 123928466015035707 186555836751088922 37369529142940546))) (.seq (.seq (.w4 44402688353960990 175856802601571218 103061802346943286 120547197241199582) (.w4 15552310724993158 118858106919783774 75790287943310930 186553336928994982)) (.seq (.w4 122515593694089378 112211903735729214 142927898135301570 110272020562387078) (.seq (.w4 222015322788797734 224547906108850346 118856431732591910 67767246070947410) (.w4 222048840700076346 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1477,28913285021949239076378436887308976147),(1281,124528694432177637733687453),(1635,4888555948530552475407666230599699),(1616,2048711556502122321361540678385683),(2086,4888536135444925799795907430547475),(1942,149915694025836263833460881),(1392,555376715500390748524035393841071988604947),(525,4594252988294132993212828209736337210955112467),(1145,94903075195733588100620307),(1948,5874008615113866098641733595378874290071308639258867856170668853757617330895685263379),(174,555376715459825929316732052993177351815187),(1947,1356855129508283597083745853578),(2070,4888536135444925799795907430457363),(2126,3211696623520844120004792789916683556654047248),(1577,1382068481922700890287515880144512420481404092130587515583475970726187961955385149304195656653111145731140456733957316624)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176275059227564197 175860453311321294 273386821114467126 177968152650255226) (.w4 60307858544334134 293791330211138554 291402791602425198 177827316352617770)) (.seq (.w4 60168220637468938 264945346425718442 189927046624511806 118295126879573174) (.w4 85359745733662887 142923242390751166 222017070844543890 118714139466075430))) (.seq (.seq (.w4 352112168345914 273387950706459886 110270826552300750 291401395738058910) (.w4 183455055113687890 191054832176796674 190915829810926894 264941940553225146)) (.seq (.w4 173042027053911326 85922382231440690 65233649122085882 60449884482373270) (.w4 60026374971918002 172619101634237718 67768065491045666 99015405188614738)))) (.seq (.seq (.seq (.w4 125893521052998602 97466073126998858 186553336928994982 172761660125155490) (.w4 125017099685139250 213008183650490538 25833809755049446 119840357306666454)) (.seq (.w4 105348463444823270 67491960161111518 124063847694272150 107883297203882874) (.w4 44121204802520742 14567689402385078 122517363101073414 175856914213311314))) (.seq (.seq (.w4 190773507488420662 31040984081337842 110270826574060362 262548939342415750) (.w4 125754445668355482 177827247700778458 230179995628934450 209491614856187338)) (.seq (.w4 10485288638287310 273106372681728338 102669821024603130 60168220528150198) (.seq (.w4 149820749510280874 97151553681560362 192886618539493254 291824617619000062) (.w4 144193521998696454 59744891406193538 118295135523116310 172619101634237230)))))) (.seq (.seq (.seq (.seq (.w4 25544260032175731 116181182626598678 173180694401194630 23013734114071366) (.w4 122517363100942338 175856914230612818 190774074424103734 31736897476202390)) (.seq (.w4 48203236157096378 20340928679448438 353830255528370 190067333151131578) (.w4 67768105147241362 293793245872848946 268883376159657994 190915829822852462))) (.seq (.seq (.w4 129975105873318842 11611184248852014 207380887557180910 172760633764551498) (.w4 273104723414553394 59887093445101518 60307858544330402 189927072395102902)) (.seq (.w4 118295126879573174 130112098018041195 116607289647275602 273104723363569054) (.seq (.w4 182327222253324874 9503763227841622 206646784350031550 116607290747456222) (.w4 113231643876595994 60449884482897574 60026374971918002 172619101634237718))))) (.seq (.seq (.seq (.w4 226135798601026850 226098844533198477 173749171869130910 78223193766433990) (.w4 98874706508188469 145595850394242290 118858519188148274 59744891410390610)) (.seq (.w4 92818179659336266 60168220527363742 149820749510280874 232675033343922986) (.w4 186553337010528306 213044983078654114 173744902669802077 213009090131595306))) (.seq (.seq (.w4 59744891403045754 172619101634237718 237530475622763810 146476980016320577) (.w4 226099218348317829 237503438825523854 93104399469740758 267191992373283710)) (.seq (.w4 187115793043099730 25548404790464634 189927063804906098 118295126879573174) (.seq (.w4 216390595105555159 95639655398578198 187114195313561642 59886913253346610) (.w4 59181924268443298 96477362946771534 186553336929257134 237533306052481186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 284646013504131141 213009089934203162 213048620869684090 226099218348317829) (.w4 213015115851696782 284650496412850782 173744937079736042 213047873567003846)) (.seq (.w4 222121327948662958 13866944145196866 20341907877206874 7389270042280134) (.w4 128287600082486510 1901427148003150 187392856960865106 146582361299161214))) (.seq (.seq (.w4 262550279338790526 173464239518982338 107883619319092022 59322910834230950) (.w4 191901387379246738 177687961899308034 60026374971919650 7644014330058034)) (.seq (.w4 176273916807284170 174021962507947398 147704885467614022 138560058186076242) (.w4 79731388737593538 186835816932248910 173464239518980194 64677210394006326)))) (.seq (.seq (.seq (.w4 59744891374078802 118150953333885622 190775092335416662 191056739046331726) (.w4 102673420361470914 186553336929519286 295094938789810338 44690429648109825)) (.seq (.w4 40888507581399130 273382822560338770 132790315083042942 175857571470707578) (.w4 118858089739916094 177684371236003410 140075065999693102 8096006913465982))) (.seq (.seq (.w4 176275059227558138 239188672361467274 148412167701594346 173323583656758990) (.w4 101972644858630978 190775517414229670 96480975126598990 122517809792353966)) (.seq (.w4 225537256253494366 60307858544333754 172619101634237718 90005962979511586) (.seq (.w4 148269428879722874 112240275220667114 143482047700733042 12878225511481694) (.w4 44543425802339082 148553798434489582 103374689701139282 138138318131895590)))))) (.seq (.seq (.seq (.seq (.w4 67769367831318618 199217537827151702 183455055114997034 190775496093799426) (.w4 177686905337353154 118858089742141614 113225931524873810 108580795535526906)) (.seq (.w4 60449884482373270 60026374971918002 172619101634237718 295094934580825378) (.w4 97888779530738937 216390595105592730 145034394918128882 172901276791674630))) (.seq (.seq (.w4 59886913253346610 60026374971917986 172619101634237718 226068596390169890) (.w4 11051862670019206 130364703429430770 199257433640337722 226098758635294205)) (.seq (.w4 273107699839997470 247207548157333451 264656900633729990 216951272972553906) (.seq (.w4 11470416794684154 137715465749602058 118858519188148274 101966193722072658) (.w4 59323679633376934 59463407835219602 189927072395102902 118295126879573174))))) (.seq (.seq (.seq (.w4 289962793218936106 122942096807103366 62561457924120627 284644716430039034) (.w4 178110930205215318 132789559130262394 173740740999057478 226099295631511038)) (.seq (.w4 142223613881816378 75790287928630866 60168220527625894 149820749510280874) (.w4 5246812689601322 258042328822253002 284645309077458202 292526028581705686))) (.seq (.seq (.w4 147708480371101390 173746156734316834 126597899992896738 142219782637031266) (.w4 59744891403050578 172619101634237718 226102739118427426 264942662028431374)) (.seq (.w4 11051738037854402 194542776235921022 25407640431070450 280425898767748326) (.seq (.w4 27374487459794822 148549353210711462 44408056210103590 280423940231599310) (.w4 120544323934818286 7971 0 0))))))))
def a6 : List (Nat × Nat) := [(1635,626446627240868571331403341840),(1882,72844864956213916915736595),(1746,7379409283991684522003),(1948,7849918987119526471407015730675731),(2087,8264852999531353612307),(1040,927853686846767123),(181,596747551203986248706420375571),(1687,626470505038461492851223683091),(1513,596747551203995255905675116563),(555,4888555948530183463953451622866963),(2096,72844864956213918325243923),(1606,76473450434692552338980883),(1537,7379400270195360014355),(1415,7600761199080277286931),(1010,72845160194196588924469267),(1951,8264843985735029104659),(828,9736183080258762858935436258312288),(1992,918983244416762628977640709583843479903267455212376557436893679339722451999539219)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69878286890376993 128286273114539910 11053203564595950 274649889288421666) (.w4 116605224730169414 118858089752105862 101966193722072658 190775517524069370)) (.seq (.w4 131070344941081934 10203805184892758 273109653993754746 177827316298221222) (.w4 96479158353074442 280460456099120814 280423871620386829 191902448225424478))) (.seq (.seq (.w4 191760254741058870 295060484566881586 101972644808170858 60449884482897574) (.w4 60026374971918002 172619101634237718 353348279962914 258045932299818170)) (.seq (.w4 268318910029045642 187115793026981898 296889839942304382 59744891403177602) (.w4 172619101634237718 273101441910115618 18225567226437515 251006811572994118)))) (.seq (.seq (.seq (.w4 11329752373203754 48598623348268626 45811493421516154 295061459589596138) (.w4 175855191871396914 118154475312190250 132364761171427686 273101454902362410)) (.seq (.w4 295097038996308606 44973300561284889 146298515647302166 48349277971484538) (.w4 72272327531239110 186553336928994982 12599615288578210 273101416251851826))) (.seq (.seq (.w4 187114925365461630 40747966605270202 62142140451064342 118157455969029450) (.w4 193590318839566002 201185169513813963 175716035037697438 201223192859443770)) (.seq (.w4 234120409181132833 248478175456991298 149821595571782078 72270673918628650) (.seq (.w4 118150944743688426 273101416251851826 18229707410834046 47218928434486266) (.w4 49047016880411538 175857201994339154 253087728770945846 139404946940299226)))))) (.seq (.seq (.seq (.seq (.w4 30470600499333058 220184610243022182 143060509478952802 193730669774705670) (.w4 176280243431216130 211933054829062 194993286958219266 145314383909160234)) (.seq (.w4 132364293120268310 187397675939336010 173042039936586630 72271077600333106) (.w4 59887303930480746 59181924268443298 122091603007834806 284086954639819050))) (.seq (.seq (.w4 59605159091968318 118295552118687386 264946218287042722 143341984465720743) (.w4 55106876449429914 283804461783516710 27374946908837346 258050364706062346)) (.seq (.w4 197531595518580090 175575370561688386 72270789882745730 60168220527625894) (.w4 11332977909499562 172619101634238782 187678742868725434 255654116676801758)))) (.seq (.seq (.seq (.w4 12603901640639102 55099539713269330 239750033040672294 49329724655214466) (.w4 268035901635232522 175434577238629542 187678743022605182 222541964375037150)) (.seq (.w4 44121277778296890 49048515782967302 143341941680439746 67767224775150946) (.w4 22449499943147466 128145952222811338 194996229093527226 173042018463980730))) (.seq (.seq (.w4 59744891380895026 172619101634237718 10485327392083234 284086954640212290) (.w4 93388116577197418 59886672681703330 149820749510280866 178249464393306922)) (.seq (.w4 18225567226301023 70375227719750 203155047670416758 224410312517681906) (.seq (.w4 62282053072132162 133071747102478466 121247216764521054 118858089739391878) (.w4 59886251654055726 149820749510280866 12599610943017770 284086954639819050))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224447060344905066 288199231358176949 136023248511766425 118858811333609930) (.w4 118151266870697554 123779555364476875 223704340375838791 72271575856519654)) (.seq (.w4 233272861672643047 36381914468388926 12602544405283310 189790282060990186) (.w4 288165511541359386 273104723318866218 65374737867837258 30337330987633166))) (.seq (.seq (.w4 120691464080297918 65379682315734906 143066196180142042 118859391183819782) (.w4 59744891382728654 172619101634237718 225537664275516706 127860328414250730)) (.seq (.w4 38216011449173290 49187758656652858 282109800794620342 205407861050770430) (.w4 202030182805602342 173040446504245142 22452901628547974 11751964812578634)))) (.seq (.seq (.seq (.w4 275323848139677266 71707930073828710 357979174930310 175857975141270906) (.w4 118858167048934190 189927063804905478 118295126879573174 288161908043612518)) (.seq (.w4 273101454902362410 145316767582192254 27237624015001171 215360510036490) (.w4 67766185330673646 206678724829973278 201047241048662190 145738103766582334))) (.seq (.seq (.w4 118858167048671050 102669821024602118 60168220528150198 149820749510280874) (.w4 121386468216214314 62283221460522298 201087020881485822 180359461482595057)) (.seq (.w4 118859313844915610 189927063804905422 118295126879573174 273101441908146534) (.seq (.w4 22452931739848058 256635241867154319 41026663674610338 14572345410787998) (.w4 212611656254134 44544765832003598 173326091981751534 175434560058889006)))))) (.seq (.seq (.seq (.seq (.w4 187256530557539198 255692633952687318 286053315237451889 257483725602099070) (.w4 70482586042466 141941559003645298 183738402483539302 67770918243076078)) (.seq (.w4 22453004711693086 187255435296444490 62282474119828302 194995494734602238) (.w4 173604985594385286 113226936642900786 92677459351373830 186553336928470678))) (.seq (.seq (.w4 118152731555074210 11751926032302438 195035060028907090 92963607467330157) (.w4 61294064637512426 147008460640555978 133354480537505894 284084571061293114)) (.seq (.w4 94226619893874986 186553336928994982 264941931909681314 115202789063824807) (.seq (.w4 122515146977381826 130823683987936986 189933575030247042 118295126879573174) (.w4 224444118267663178 123922874206981841 205834055073074586 133070145157273506))))) (.seq (.seq (.seq (.w4 98593458927111874 189933575030248394 118295126879573174 288131672522953546) (.w4 286478005993931022 245806989331075914 81278417658814034 60730221453313914)) (.seq (.w4 140530533422665662 120260959065277130 48203537072456638 277186939480638078) (.w4 118857011677043762 82967027928473170 260438327882745526 258747687020464718))) (.seq (.seq (.w4 195276879420920778 189927046624512878 118295126879573174 290447758468093359) (.w4 60767033460201957 71156884111757 200622786478015026 47364927286477246)) (.seq (.w4 142076347903188390 22453837974020158 137997610743300298 195278975426825850) (.seq (.w4 115199481997495702 101266522099486146 98594245117024658 175856927094016662) (.w4 273104723414553390 59744891382729554 75729606 0))))))))
def a7 : List (Nat × Nat) := [(1882,8892195429225331654675),(2018,39880896830889171394476177019311235091),(2096,326705137768400732953619523410093108895763),(188,139193417322195221482704373450999539627672500240089107),(663,626470807565266996660880375827),(2047,918844285749805075),(2065,115457138711693739663302715),(1657,8397467276604047592814662151946270),(1816,1360992240550878247754518383336388151719212719545759531027),(1385,4056957341695207312414070127730707),(1594,2821370971920962446736322198804954646474924051),(1387,856080340018001460350726116268610109547759854434410637387577558573075),(2063,113643749982281690096607287),(431,1025081454663580028419758563473),(577,67145710285458221727324065349100561178750159989824215121200093332128882409659488543449107)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92818179659335941 60168220527363742 227365022534928042 258891877746545846) (.w4 44126581047925946 17382576622600194 172760633749086466 187116209680880438)) (.seq (.w4 264764920083845970 1902475206526590 145319915685871818 264662557139471986) (.w4 81282520434020418 227369360516127930 59181924268449362 96477362946771534))) (.seq (.seq (.w4 186553336929257134 118152731555074210 27515692953143559 30473795864952930) (.w4 214136454481248698 7111497413894150 276206222474808050 145878609441394290)) (.seq (.w4 172901302448231214 59886676866571858 149820749510280866 118715677162935082) (.w4 94649661091286394 26810502294577251 143623961943278434 178951455481470118)))) (.seq (.seq (.seq (.w4 212868459768647562 130681043709533882 173463492168716122 59886775814394694) (.w4 149820749510280866 178245929635222314 353348225043074 258045932299818170)) (.seq (.w4 59886676889903014 149820749510280866 142461646178161450 65378922179141694) (.w4 230323112472022218 180076659426793498 221309823043575830 173042018461094790))) (.seq (.seq (.w4 68471900043021618 97040321490388998 186553336928470678 118715681508495522) (.w4 178249464341138810 88565201070263670 112244776350320914 215685662122644458)) (.seq (.w4 97464166074227658 189927063804905946 118295126879573174 289290426769839046) (.seq (.w4 123920361447822422 137115992586784050 21748166179888574 205971807623774846) (.w4 186553336961507426 62279948678008994 264944272715090182 215122802427076707)))))) (.seq (.seq (.seq (.seq (.w4 215687809642728158 94930479099746370 145597379163133994 59610660813213514) (.w4 94226860217927322 59744891390199814 172619101634237718 62279961512185122)) (.seq (.w4 218641239635957471 249323128649357282 99719711033333746 137856847550155402) (.w4 219627136424939590 81277800319883530 273104723462393134 101966283906287262))) (.seq (.seq (.w4 59886251641342582 149820749510280866 118157206860403498 193450877392360870) (.w4 118856419082572802 59744891410390610 81312915756878518 35115513221944149)) (.seq (.w4 8655628264472590 290939846770103082 56091055314375582 71741010288054) (.w4 188383706174525210 40884513105186074 231732471637411142 187398616637965950)))) (.seq (.seq (.seq (.w4 137716071323468414 118858102624686982 59744891410384686 9922244425616670) (.w4 81284234022165750 227369313196247702 172619101634237718 67910211731164450)) (.seq (.w4 118856487581583290 69427668635164242 25407413845034810 58482635058512830) (.w4 128142168397779042 81284066579779410 95357609090285850 175856927094015694))) (.seq (.seq (.w4 70306709928219446 189927063804906322 186554479445085474 264946218287042722) (.w4 224411876100868858 179654919518068151 118855289479433014 59886878734229074)) (.seq (.w4 186554479581136546 60168220632748194 263926877541959338 55666042593806770) (.seq (.w4 49047016891553670 146298068734903654 180220257365986506 118858089742144810) (.w4 59886913104453202 59181924268443298 60168220718467834 174027623210485418))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206010208874464298 201749240465398709 180782786508293906 172619101570667702) (.w4 68470933675380018 59322910834230950 59463407810184850 123922452114410794)) (.seq (.w4 179656903783028090 127860693261426786 8233445992239138 146446150825743558) (.w4 258748889805035542 273104723465149630 92677459351374674 59605158904530582))) (.seq (.seq (.w4 60026374971917978 172619101634237718 224411876106505506 28922329129983415) (.w4 203442398177333166 269727178260024902 148695386305134874 148130658356500750)) (.seq (.w4 94648810797469382 172760633574886142 273104723414553394 59885890862253870) (.w4 149820749510280866 206008117200229162 202036118502180209 235954458847417614)))) (.seq (.seq (.seq (.w4 175858073983849422 101972644808168246 60168220527625894 149820749510280874) (.w4 174025608870826794 67909211918734951 139401936188411874 175714355599840618)) (.seq (.w4 69457629352073287 64253241238556442 70300349225307442 121672014822182174) (.w4 143062322186193171 212169325000070190 63967570146694790 175858348741953210))) (.seq (.seq (.w4 64677210394006326 118152370704813202 146015829394132346 145738134014071870) (.w4 143026425768251210 120542511573175366 218638181498291994 99296115790646658)) (.seq (.w4 115198099025236982 174023324041022914 22450526440199898 145597379277557298) (.seq (.w4 101967765725318986 92677459351374546 186553336928470678 121389693787246754) (.w4 288160310210402570 194998638690899678 219873299346824554 353349110536122)))))) (.seq (.seq (.seq (.seq (.w4 121954924248897238 264662290942991534 172901298153134066 59744891410386226) (.w4 189927072395102902 118295126879573174 273101347619147130 65093576423215946)) (.seq (.w4 120260959172233674 263956533240564171 88173065211544346 179797959078384750) (.w4 203440530058450874 217935782544216142 94930453301887614 146582301179186742))) (.seq (.seq (.w4 201752491869279454 225540619042619674 175859658693351134 113231643876594486) (.w4 81840672748014418 189927046624512586 118295126879573174 224411875969801578)) (.seq (.w4 287879479738801591 139681959468666986 118010280225871046 194013192566805934) (.seq (.w4 123922908394622246 201472743498778502 61294086252071174 59610660813214662) (.w4 59744891410384538 96477354356574918 118295655076923054 227365035353378078))))) (.seq (.seq (.seq (.w4 258751140258190518 254072311435430650 161221272002432354 287917339862175026) (.w4 287879462320145893 211740932172352950 34415695386444222 53270370085306742)) (.seq (.w4 493408031540490 49469229304578066 297309440992544134 175716108049519494) (.w4 46519050649408718 47786087590986794 123921143302357367 137716067167568246))) (.seq (.seq (.w4 232713906155492550 258748889737664534 92682574844206270 59605158904530582) (.w4 60026374971917978 172619101634237718 194995395988098338 195316616554417450)) (.seq (.w4 221310488788406225 123925717386729958 217935653794548498 148130658437763202) (.seq (.w4 80154172349682686 207801751499640142 61294197776389886 173042018461094790) (.w4 101966284105256242 193562630 0 0))))))))
def a8 : List (Nat × Nat) := [(586,2676323559362056423108815842609687955605970956),(28,319899822838368199735255879097565776838675),(1428,1551040401873530426424972128207577985456039642590207148051),(1594,42040892324039659687944863494078734355),(577,958242063894212519519799869459),(63,5821645806156682081471349932818451),(2072,64306536302864545866556131625010987027),(1276,4315493680624410416773984492377450943841763347),(626,4861906859580591723670679452145932593405566995),(1901,42040892324039659687953870693333475347),(1387,42041014038310367224593467793801224211),(1476,558211272785267727356754367071094294560750591093853449465686018308248240260200306528617627652)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59887303915804433 149820749510280866 118715677162935082 52151641658984170) (.w4 12316525355794798 67768715064051694 99715527915149714 118857252262447754)) (.seq (.w4 59886006855867986 59181924272506530 172619101634237718 118715690047704354) (.w4 65376893932635882 146864059693080638 116323049619527826 22454211644558786))) (.seq (.seq (.w4 94930478972081934 146582301179189290 207805784432513866 175858340274574766) (.w4 101972644808168246 97040321490388998 186553336928470678 264941931909681314)) (.seq (.w4 118014660215936422 105765487374572418 117594351410286014 96901499740291186) (.w4 212869726995156418 221734749822195418 267193018764036826 173741114559500370)))) (.seq (.seq (.seq (.w4 138560586467448006 194998638580535354 175716112344879934 117730020967386418) (.w4 189927063804906102 118295126879573174 288445843031432554 173184748929876782)) (.seq (.w4 145142384386577218 139263526553592142 224410338467976922 258043539962003674) (.w4 179516140390124954 215686697152353246 178108731177896542 261002089690632198))) (.seq (.seq (.w4 207380887557181442 118858085444294054 59744891406196306 172619101634237718) (.w4 125578975982718242 11896108190472590 224449443948462402 96939548791215645)) (.seq (.w4 25410729538293657 251009766728994138 247631160716235670 197533141706804034) (.seq (.w4 118858162753966982 59744891410390610 189927072395102902 118295126879573174) (.w4 121249248370428666 252275545119425691 23151873065423702 44128016610820102)))))) (.seq (.seq (.seq (.seq (.w4 268598946346106882 175852756783662982 273104723416781622 258746557480635690) (.w4 253964497986983118 178110925946293810 60026374971922750 172619101634237718)) (.seq (.w4 145987711248964798 123921143274736318 118858244430175282 59744891410390610) (.w4 189927072395102902 149820749545147682 258889627285132074 70446656194711090))) (.seq (.seq (.w4 1761699167804270 216951272942673250 38073392701185074 125612647216513314) (.w4 70306709928218442 59886732705335002 59181924268443298 96477362946771534)) (.seq (.w4 118295655076923054 172619101634238782 258889567025044666 30611221071370474) (.w4 225958411994464734 233276134417833682 49332825643357370 360706634613514)))) (.seq (.seq (.seq (.w4 115194989418454446 101406813061319914 264659327309908866 118858106919785966) (.w4 59886006857042770 173743386551715490 178110925828722234 60168220683735106)) (.seq (.w4 149820749510280874 118296707529118506 221318034832297658 22314689581224758) (.w4 267373939974671866 71707934366309433 118858076832994486 62735940958756434))) (.seq (.seq (.w4 147566772241764457 273104723456366174 101374326936374010 69597653728431202) (.w4 267054853961484226 67767014111907782 173042108700630446 101966455760294786)) (.seq (.w4 258747695610661586 22309849081384234 178110925828722234 60168220683735106) (.seq (.w4 149820749510280874 118296707529118506 273104938011266746 96761525692765382) (.w4 267334640904116762 178107202204933062 137997576256553250 98875836012367354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 273104723462397118 96477371536968530 118295655076923054 172619101634238782) (.w4 147676561089305786 254003732513887430 250308205140449277 59744891406193606)) (.seq (.w4 172619101634237718 217232678285970722 174307118360368882 40322503775948146) (.w4 172897106137645574 59886775723692922 60307858544330402 189927072395102902))) (.seq (.seq (.w4 118295126879573174 145880245866401146 48731458211221322 49193475400602886) (.w4 38352067236135922 267335293686318378 10203805152775858 145597379343745662)) (.seq (.w4 172759718818024946 253964502400832382 117873450105805034 130815832698819871) (.w4 274652088478141022 59744891372904018 172619101634237718 67768065277398306)))) (.seq (.seq (.seq (.w4 10206313445264158 126038261518112754 97469045233750130 186553336928994982) (.w4 121389693787246754 186658414414205894 51721879546430998 126456501022032510)) (.seq (.w4 8233454571425242 187822512755905346 118008483895022814 12318604206217370) (.w4 12879062931017410 27374946874753174 44124958548623362 258045605951243502))) (.seq (.seq (.w4 117869718883473810 103656942000737482 93385918538517914 215686697291552474) (.w4 118858085444295626 97463822495325778 59323812777363110 149820749510280850)) (.seq (.w4 178106996033131306 94367507562173386 36104467933369178 290384782449776874) (.seq (.w4 208365633361483922 99721338944035302 133074066314172466 11470416896921158) (.w4 126316433683060286 94372644403220318 175852576271438682 118858089739391790)))))) (.seq (.seq (.seq (.seq (.w4 72271812034502226 189927063804906686 118295126879573174 36104468109270066) (.w4 146868431900804083 65376113238806466 172619101690730210 101966116402433330)) (.seq (.w4 128005218923251366 125749257498984774 143168726788281162 120685142927672090) (.w4 290416138756626158 72277034765191626 59323348920895142 235069481958049426))) (.seq (.seq (.w4 147112163749989054 184016334302153162 190635510185792618 58484219835911370) (.w4 99715527906627662 11051799377022582 137856847358132514 225535662779211678)) (.seq (.w4 224407027003491314 273104723414553478 92677459351374674 186553336928470678) (.seq (.w4 191195488011489442 264944272742618430 110693816419653867 212868417004047038) (.w4 99292366149326582 131102410070624850 267194650805472974 11470416696381522))))) (.seq (.seq (.seq (.w4 146159745141899602 175718504689111182 117730020967386418 189927063804906194) (.w4 118295126879573174 97151802861100394 129975105711179654 273106458430603558)) (.seq (.w4 132231114503919851 220894233282940182 224410338349357054 258043539962003606) (.w4 98167235067841410 178251667802232738 173746156847961030 261002089549862114))) (.seq (.seq (.w4 137575320947986434 172761217869879046 59886672571601714 149820749510280866) (.w4 195035059874501418 176275201013515493 129554168932671746 288586207870258810)) (.seq (.w4 173042108506243394 206252276553719378 351845914313986 82543892023674494) (.seq (.w4 37506757587047314 187397276473951530 147989942335639430 119282771786796886) (.w4 186835816984021222 254001262935349346 0 0))))))))
def a9 : List (Nat × Nat) := [(688,7600959364065380540435),(445,11115310170444104569570806701735955),(1351,14610596011285444403338),(818,35354263737441183812733377612206991787907416072211),(1467,1188498911459547669882530431129),(1385,7379562415181148422163),(1804,6557248634916680927025143246094904695076332099549371743026941940978658533554950135824)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64677210394008625 264940145098295530 183455054952863022 177687961911628738) (.w4 60307858544334246 172619101634237718 249570502678351138 118291896987223882)) (.seq (.w4 273104723414159522 65937319383467902 190916267787224734 83670705704899918) (.w4 215258914077609638 17387434338356534 28927637907636874 117869650160455330))) (.seq (.seq (.w4 297313937900116158 16537215396414722 44121213336880506 46514425112888558) (.w4 127021302024835922 132653043620581018 172901302447969158 59885774943359798)) (.seq (.w4 59181924251666082 118154982134846806 11751900264467754 211180871734107730) (.w4 224444715291312726 33676365076173285 120686564556473026 71426657032278002)))) (.seq (.seq (.seq (.w4 62142045763870658 118151327194352946 220924646092244870 112100834812435177) (.w4 161219176006492322 97184864469716874 97464166052729730 59324164964681382)) (.seq (.w4 118574699211982482 177827316305693422 60168220582156554 34270413963462314) (.w4 187397345233010698 146724142515163230 122517264439382970 65375327219390599))) (.seq (.seq (.w4 28930524027587087 33673637853990242 142360137765946050 62142045791652010) (.w4 72270674062282034 31041593864981790 71850656201511398 224412666227134602)) (.seq (.w4 44402688339018702 128428269025825682 175855969340690266 59885946691588918) (.seq (.w4 12599009715095202 67773435038073130 177827316356683298 96479158353074442) (.w4 224446935733700270 142047658720042593 187397753390301858 175852232623199122)))))) (.seq (.seq (.seq (.seq (.w4 24317681937355582 26642922353139273 273671156559446810 27374946920896198) (.w4 120685168688693258 62137454653671406 175716052215337862 273101416140311858)) (.seq (.w4 38211647737234046 260579220035109659 71569292824484202 208227374048943714) (.w4 44121213336880506 73963269043848430 298293959250220482 118858171343901574))) (.seq (.seq (.w4 114773627310245838 59322910834230950 60307858550359698 118574699156278682) (.w4 11751900264467182 174022589461765714 142041568237258026 24282596216607950)) (.seq (.w4 220927953171842286 273101480807962309 290700932675372094 53270851051133282) (.w4 71847984601564390 12601367635628934 270398877912866386 50602959048999774)))) (.seq (.seq (.seq (.w4 24419507043239166 351858776409466 44547772499693366 176276468049183982) (.w4 140250625952913266 121952094037020778 174023323873642550 173604981302304350)) (.seq (.w4 64672503162671926 59744891382729098 192178880798985246 120969727607248174) (.w4 10485327392083354 177827316305698386 96479158353074442 22453455571715758))) (.seq (.seq (.w4 140668002468798047 23155687045013666 49188578961592806 247636409235472386) (.w4 257203478753510734 175434560057971590 12599623830410170 297174857099746898)) (.seq (.w4 76852209452522 31039593402401926 172760633633081338 12601367637988150) (.seq (.w4 46519050649411154 56225972209419326 187401039027701106 227824120163406726) (.w4 71307216880289 100282957364268998 147850519162459758 174028881737881494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173323583725962038 175575297547244334 59886006826372402 122515675315373730) (.w4 273101416140311278 225537251948431238 60168220582155194 273559178215753386)) (.seq (.w4 128847943084083181 62135611892238330 227789004468323566 128146793917912270) (.w4 175852177002008118 59886006871593782 12599744154502818 67773435038073130))) (.seq (.seq (.w4 177687961899308034 60026374971919650 174726714108122418 38212420713514118) (.w4 90849108964053863 211180258604552038 118856994618017510 10488548574824238)) (.seq (.w4 177685286032186962 198757401797005138 40745197283509678 112069203466322802) (.w4 120545423588924138 30758973272431366 138699855167164226 48487807965403490)))) (.seq (.seq (.seq (.w4 28922217473971910 56507297745798566 37085653224980590 351863048306702) (.w4 44404041269314802 174023070609511314 137856581082353186 199356720491077214)) (.seq (.w4 175851876109320526 175434560058889022 70306709928219518 59744891382729874) (.w4 59181924283254654 191901387366405462 110271427865546094 177827316334267690))) (.seq (.seq (.w4 96479158353074442 224446935733700270 173323978783785189 272962318498763586) (.w4 273524418977405118 273104723377062122 191760692720633646 146583916087414046)) (.seq (.w4 57636533772719034 188661568860523298 224550259739921778 118714139465944358) (.seq (.w4 12878715024638774 352112190489978 46514884674389230 146583812891939666) (.w4 224410419994497134 175859242078898926 118858171346129718 59886775625522770)))))) (.seq (.seq (.seq (.seq (.w4 59181924242884258 118152860421004650 96480975126596670 183457142250210990) (.w4 177687961911628738 60307858544334246 172619101634237718 272962318453017890)) (.seq (.w4 64677210394007742 190775517537568510 188378237365882142 205696186537282974) (.w4 8797211898874994 65093195046132458 128428337631921390 8233446026056910))) (.seq (.seq (.w4 175855548433240158 175434560058757950 59887256850731906 59181924283254434) (.w4 225537647083328446 21782744942711738 234822485766901661 176701300605388618)) (.seq (.w4 187392268770938422 257205604855517262 175434560057971590 251044186543693394) (.seq (.w4 48626015730729993 352962605810814 187393110518072558 175716108049519494) (.w4 56226122389230418 189649930992032542 73964033507397738 172760633538708778))))) (.seq (.seq (.seq (.w4 174030238898918198 39762083558231863 36663350624067166 69031749001478394) (.w4 176275707808646970 9927711712939554 137011958689366250 118571997745582930)) (.seq (.w4 116320416851236718 97886644973276610 122097074966697370 175434560060987626) (.w4 113231643876594562 59744891410384602 264940127917902862 120969727606986058))) (.seq (.seq (.w4 177827316345277850 190912234813590198 225537655673263198 60449884608861114) (.w4 149820749510280882 242391988829229866 113226734722681866 59324164964681382)) (.seq (.w4 84939434789013138 73821135602254714 118015395744516250 119838648045080342) (.seq (.w4 118858106919785278 85922042729930322 192038778965132966 12877748748094750) (.w4 187397345233010698 144331605213122570 183455055001359238 31356158394176450))))))))
def a10 : List (Nat × Nat) := [(1804,4543735172182847452139946743701523),(466,116970989350485867588943891),(1416,4315520900388667721451130629786454499774701587),(1145,11584848044704125001747),(643,8397370714862578287095401977856030),(172,157772420337980888643518483),(1944,61147084269006323795943710228532822035),(198,1395275981447960184040578523958685241085033560885094175767738062315539),(1569,1292471667408834018660963590163),(510,61149355898881932672301186632445722643),(1618,4868095251682523428781320009261075),(1241,33618262209764224173887597557999635709498017079310),(1624,157163363651543518543505139921230750057504057519136761662742585368),(1943,86444025629398884619116563),(205,20218536815181920567315),(525,1471360361411255549389269305090543195877462681060435451916),(973,7012983177252323894188404211362902687892750097909157962018172881948794892),(1594,626455694664153545517977575443),(770,526799145900181074632752268711734290055292),(222,4639587817430840972166306482153320010475052554050284042900156778128966665834867337033379156787219)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60449884592735097 149820749510280882 127723305914405674 28366740852212603) (.w4 158404855801254254 159671540442535086 162204888249340366 164597494272954894)) (.seq (.w4 36384323713438266 189227310721864130 227787874802402662 191898187560719166) (.w4 175434250823078438 161922678726660494 191762913294877738 12878985604694266))) (.seq (.seq (.w4 117871265048887306 156153017332338582 155167820553064782 154604853419118902) (.w4 153901144501981478 152634477041357074 151649275966591206 150382604210868430)) (.seq (.w4 633359612450510 144472750709867766 175855896351020334 150243133707193754) (.w4 185989167310114986 68614205101117630 184582496783897410 28923660639474810)))) (.seq (.seq (.seq (.w4 65656024795776678 273105131284663854 110276882451601642 60026374971921410) (.w4 177968152680797490 194997212722566454 189927080985299814 118295126879573174)) (.seq (.w4 109290276894704507 273526991794801682 42295044917101578 165297135818966650) (.w4 167271596749034090 169523460989063842 171775333819421410 194434099510711066))) (.seq (.seq (.w4 100560713070613286 108443854914259658 65656024804427678 8374187757080110) (.w4 296889766834277102 113231643876594562 59887303934937810 59181924244981410)) (.seq (.w4 192178855028393810 180217719105721678 60026374971921342 37510739020551474) (.seq (.w4 167553110472200210 353473695121658 144472750709867758 175855896351020334) (.w4 177968152629285686 194997212722566454 189927080985299814 118295126879573174)))))) (.seq (.seq (.seq (.seq (.w4 206220869577805838 188660091457574726 222858923171317990 219621071771079870) (.w4 64677210394005102 120965694510794986 37510739020549406 49329608754270226)) (.seq (.w4 71745322549258 144472750709867750 175855896351020334 177968152629285686) (.w4 194997212722566454 189927080985299814 118295126879573174 90849109110720743))) (.seq (.seq (.w4 273665418484191254 48344811287809442 139266189437634730 118152624080361802) (.w4 49332907077338410 187397345233010698 144331605213122570 194469305361044410)) (.seq (.w4 36383701016840905 194430594696417310 12458882143554838 80153618219992966) (.w4 175715167451155758 97462856276577586 59322842114754214 180217719055910546)))) (.seq (.seq (.seq (.w4 60026374971921342 37510739020551474 12878599270240274 187397345233010698) (.w4 144331605213122570 122517264439384298 225537655673263198 60449884608861114)) (.seq (.w4 149820749510280882 85186629493396266 31881402721962418 39759450964168038) (.w4 117874086930746666 123923393645582666 97890557669609502 122097074966697370))) (.seq (.seq (.w4 8797211898876710 174027283839254538 144327713969603626 224410123647651858) (.w4 175434560060984382 85928571135660930 59744891410384602 191901387379252586)) (.seq (.w4 60168220637598722 183455055018002090 177687961911628738 60307858544334246) (.seq (.w4 172619101634237718 100276312139468066 128709000861781902 71854238286024398) (.w4 122090155557585230 59744891382734418 60168220637598722 145030666975250090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264942863885862186 176275059227559290 174027726317098190 173042108703510610) (.w4 191056571599359386 102673948597885194 186553336929519286 253999592190054562)) (.seq (.w4 149680759260649665 48629078121584830 148413619378395466 44402688359472178) (.w4 187393110515979154 147708480143164714 224410351275413638 118858089742142750))) (.seq (.seq (.w4 101966193716829778 191762913215710886 177827316421301550 190912234813590198) (.w4 191056571599359386 102673948597885194 186553336929519286 224444719635435682)) (.seq (.w4 228917477056646165 126737168512785222 49334749650292130 176277515989876746) (.w4 46519458862535506 125751013974934142 126597221329997306 11896112485305798)))) (.seq (.seq (.seq (.w4 12596325193417038 273104723414553478 59744891422312454 225533665539197982) (.w4 42292724668796314 199501164503041382 18370526476173690 65094767037973882)) (.seq (.w4 69878286830075906 98447941172659430 129975105782093082 187397276473822766) (.w4 38492057410404646 144752911305736834 137575320947986442 186552808756157678))) (.seq (.seq (.w4 273104723414553390 59744891372898254 177827316420515118 96479158353074442) (.w4 122517809792353966 132926847783574767 9503754418363986 120969293891968138)) (.seq (.w4 126734419773392051 10207257377218130 128951577584664846 27944725938372922) (.seq (.w4 126593708052611867 274650061309418130 101972644808166690 60168220527625894) (.w4 177687961899304618 126030732330963751 56225972077829714 37512938164651378)))))) (.seq (.seq (.seq (.seq (.w4 22449049053893458 125893521004889414 173042108612021722 131519236682713319) (.w4 80150311246433986 123922908400917554 87333549539662594 191760250534694194)) (.seq (.w4 239362975023437102 50177216253330053 58476428619743886 44123335081264046) (.w4 128287600259434550 187393385393881138 147989942224748682 67768946923474774))) (.seq (.seq (.w4 175854496252501846 173042039936324790 61715534234324274 190771488735038290) (.w4 177687961899308034 60026374971919650 239364546913178930 148407993118691021)) (.seq (.w4 118295122667965966 9361299130130002 97890557570911918 46514429245330842) (.w4 144752911397101710 137575320947986442 122518832181353106 191902448225424478)))) (.seq (.seq (.seq (.w4 177827247700776246 194997212690322762 101972644808170858 60449884482897574) (.w4 60026374971918002 172619101634237718 196403220769508642 93949826223115678)) (.seq (.w4 44405677697335306 257767292158413442 178108731146833594 187115793080325342) (.w4 292808384208375450 273101480562858214 189927063804906098 118295126879573174))) (.seq (.seq (.w4 147986974612560103 98306490908868618 122514824935054502 146585934750746318) (.w4 138142810678039370 94090911693475954 186553336928994982 195030584569172130)) (.seq (.w4 201891073220477433 21044216812080214 130960186459363210 9500031840095890) (.seq (.w4 273106376977486658 119418903981297050 132088294055543290 21045174423066450) (.w4 131663985667277634 16617114 0 0))))))))
def a11 : List (Nat × Nat) := [(273,8855148809891133005843),(300,7416302772139372060691),(1804,9371657637358870208531),(198,711654512695713811),(1225,958226344685352705407836495891),(620,8264852992934283845651),(1882,864785697327775763),(1593,4056957341695207370972410155638803),(1385,37222440789798715615080812149087936531),(930,60926953714236739304371493210325378025133901225654294386520137803283802921400857899720716),(126,4088738650743008201780521143328649189637299559141867353000943693408845295743555812163081975521292)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 261282787238412793 101262557969452250 97745782939392402 93104430784383750) (.w4 173042177420495742 103234059666787634 59744891403176562 189927046624512710)) (.seq (.w4 118295126879573174 224271138459816782 173749171878567274 18367288080405702) (.w4 70783249874954 245801762421933286 288160297439108355 119317707075427922))) (.seq (.seq (.w4 118295552185145249 245803733733416910 133040085659489226 130999751792591118) (.w4 237217050278694493 258043539962004858 212873424858317894 286474797698059914)) (.seq (.w4 186555042149634890 245841293314952482 191622167261944309 103519442896095834) (.w4 172619101570665206 94086122923691314 59605158905054886 60026374971917978)))) (.seq (.seq (.seq (.w4 34270606252282954 136163530741711582 146866176933299438 118856715317222574) (.w4 189927063804905262 118295126879573174 9922244294679914 33989131252112978)) (.seq (.w4 136022784663421662 215399621630166586 137715534469730358 9929966697651538) (.w4 64677210394001642 186553336928994982 264941931909681314 123922930030546206))) (.seq (.seq (.w4 121952072529025126 232715950490979706 273104723423207374 92677459351374674) (.w4 186553336928470678 245801633493356706 264945166040894110 64249062427631567)) (.seq (.w4 64677210394003222 143032447331665662 33961404983615198 25832048620929026) (.seq (.w4 147567416349885042 67914323013604174 117025070612809666 253686351697219010) (.w4 173604985597272050 118858076832994102 70300190112685650 97040321490389842)))))) (.seq (.seq (.seq (.seq (.w4 95634741902509718 98729218652443590 231025965516948290 223562718116909982) (.w4 72020196656362 8092669728849926 123922624879201562 230037454203067906)) (.seq (.w4 229900225653840110 29344056345955082 173042035641488262 64672503162803066) (.w4 65234697133295566 60168220527101590 118574939679557290 8236156154352582))) (.seq (.seq (.w4 261287481628630262 59744891404486350 172619101634237718 187114701153471778) (.w4 183455050788573002 102673437515257762 186553336929519286 194995400197083298)) (.seq (.w4 286478658954402022 216668896138272003 183457829566616898 117869601790331466) (.seq (.w4 188381382362597562 273529585823187034 173464243658359826 288163613286927666) (.w4 56056954470207522 47922761956786178 44408057071475110 121809544111259658))))) (.seq (.seq (.seq (.w4 123922891202039870 183738290956604794 46659788125705166 187118567582666786) (.w4 175855960815506638 101966283961602870 92677459351374642 60449884482373270)) (.seq (.w4 59463407835219634 189927072395102902 118295126879573174 194994708661079482) (.w4 9543299488481514 136165953139185073 71406010172126 147141939844022870))) (.seq (.seq (.w4 145315663777304654 74100093708077130 186553336929519286 264941931909681314) (.w4 34130496657593779 25404643704636038 218113220582117274 218074724709894077)) (.seq (.w4 21049263336261514 139404938380772162 115762547896160074 230319990137490882) (.seq (.w4 184020783729937122 212872999708595298 8233433157145918 118861551565348862) (.w4 107878396593643090 59323812777363110 149820749510280850 245801642032698154))))))) (.seq (.seq (.seq (.seq (.seq (.w4 264945166040894110 25404643557023695 65091094938322374 204147954063314502) (.w4 29347548149776666 98735583855973598 225676623582267086 225538763744939870)) (.seq (.w4 95639865913971710 118858085444292006 70303656239373906 59744891403044762) (.w4 172619101634237718 264945166040894754 233808896238882090 8064109442176378))) (.seq (.seq (.w4 273106389862121706 44404268873457135 268183511310991710 96760624683879870) (.w4 230324199261015334 266494614180269506 121388925019032326 117732486138369350)) (.seq (.w4 59323812809476722 59463407835219602 95353348585491742 101967323443172354) (.w4 273104723309037222 189927072395102902 118295126879573174 90291427843740614)))) (.seq (.seq (.seq (.w4 65093117818767138 181906671950170050 46376187345572910 64677210394002242) (.w4 88737857652328398 118152894709959586 61294086185094442 137963471099595510)) (.seq (.w4 117556539596018886 239186451778966574 104363867908544914 193726924564530470) (.w4 212871049869860026 98734235229160902 118858244363192982 94086603800649298))) (.seq (.seq (.w4 97040321490389922 60449884482373270 59463407835219634 189927072395102902) (.w4 118295126879573174 264945166040894906 49294893627415370 146726070819161546)) (.seq (.w4 49017369889152174 22449122121287230 146302402495190286 174029963900948526) (.seq (.w4 173042108663534410 137857672109393263 100701394552919087 94934142685875650) (.w4 182332518070291834 59886913253346610 59181924268443298 172619101634237718)))))) (.seq (.seq (.seq (.seq (.w4 180501310313303330 273104723430938546 66535453708978762 49048713351464505) (.w4 47507937011500498 273101347545351306 244708452660872818 44973566777296265)) (.seq (.w4 60869992485028826 65093134978846042 58062548441307190 115483189159497266) (.w4 100699701248888886 182190187138848870 60874871654650882 145312601563530202))) (.seq (.seq (.w4 22453339798179378 258750341456790822 59886913109695722 59323679640585890) (.w4 59463407835219602 189927072395102902 118295126879573174 8234635597250842)) (.seq (.w4 53799979301019646 176274921974731686 54113983069492842 70375210681574) (.seq (.w4 49048515978527678 237219245041320574 146724546239206622 173042108629848142) (.w4 29347539614503802 206956982972356247 60590055042652598 218076889404213050))))) (.seq (.seq (.seq (.w4 145738125241424114 121670511662666570 205835605656407490 184017996294982406) (.w4 247351579826525290 191197717027166114 29345258917006714 288160258672366638)) (.seq (.w4 101972644808164806 74663297064961702 59181924272507158 189927055214708562) (.w4 118295126879573174 118579419424167334 230001828675656522 46379232360339730))) (.seq (.seq (.w4 95351518910944482 227365864300548226 183175336675055882 245801642189325766) (.w4 273104723462264230 68471899854145326 59744891413006962 189927046624511686)) (.seq (.w4 118295126879573174 125861344312626618 260857246168716486 11896111477530194) (.seq (.w4 125299051496800554 27373602743851286 118016258849832970 259316572822113558) (.w4 266836858 0 0 0))))))))
def a12 : List (Nat × Nat) := [(847,7527172388870859268115),(930,1094461581339140115),(1975,5152227271563011981347427440926739),(1388,856080340068261182611929322151338838666304517675449797974061182599187),(1549,272257798659792858991434065951302686736403),(1603,145079400379498799543091345),(1915,86444025696947379391062030),(1292,927851485944184851),(1289,39881464768077097064694827020401877011),(1291,918844286689443859),(1738,345766765688338466250200481710488902950931),(432,1375046147315317825343418949572909291964861628474610010442609327276051),(246,347128892766868604457276878443443357548563),(1593,495234050499903243526905274387),(1385,62267059119430797380558867),(1746,711647912471830547),(2035,7012672820104413358141157628743542855213051138043087924904512990079524523065462702099)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173604985541304269 87330624531794546 93101587342105418 286510123750987174) (.w4 131523239718620841 118016611119074766 123781848926198658 196120643079965966)) (.seq (.w4 266494614180531014 122514824826654146 175717250550535898 117730020967386418) (.w4 59744891403176658 189927046624512710 118295126879573174 178106910270361018))) (.seq (.seq (.w4 194994670004933578 245800688531737974 133040854556410650 268218802934841634) (.w4 10207301325884917 224273372021202942 34276507479416402 79732075678469914)) (.seq (.w4 252276030324277910 59324478529150006 107878156070225554 60449884482897574) (.w4 149820749510280882 12599705432298282 127861878718005570 254138783583764814)))) (.seq (.seq (.seq (.w4 2042357927182413 254105252719953398 278031162430653298 59326127964098622) (.w4 59887093497267858 149820749510280866 118155965619834146 12604090653147970)) (.seq (.w4 61294928087023938 176699075819671286 145457913194812314 122515683891024682) (.w4 143032228339454854 49648832036018498 110837861073489889 21041768760937910))) (.seq (.seq (.w4 176562933820497530 175855930723212158 59887304004408118 121252190363649698) (.w4 264943873101470954 273108996756406630 191619994032475546 59463407835223114)) (.seq (.w4 149818666448000278 255935281412936490 66923422400974790 208223177865501170) (.seq (.w4 212021668333817834 173467310394511234 107878877675197254 59322910834230950) (.w4 118152744394360466 229191345543250754 182753476407530870 149816871033440846)))))) (.seq (.seq (.seq (.seq (.w4 11757290556035882 44121205001231550 258043539962004234 255935457449971098) (.w4 120685164501208866 296185701481646298 121811163234635482 193306717717994142)) (.seq (.w4 268035901635232978 254107245624888890 122515142740219258 59326213771957322) (.w4 107878156070225554 102669821024603326 118720156759819958 92824321520244966))) (.seq (.seq (.w4 186553336928732830 181908471616179490 122942530473361766 258890722317896346) (.w4 188799343007931447 247636361789638098 173042009874043734 222690643064722298)) (.seq (.w4 492664978341946 31041367412769434 145456659088867926 181904099360969514) (.w4 273989040080879938 227084097211407289 21041201549476806 140812369092747246)))) (.seq (.seq (.seq (.w4 291546067456171910 69596820503595474 67771012779546862 254107563382999786) (.w4 118856560695510734 59887303923664846 59181924242884258 123639723969940326)) (.seq (.w4 178249464393177318 59605159091965302 118295552118687386 181904099360706722) (.w4 258886955586231658 90148401326038610 183455690625451750 122520610166342078))) (.seq (.seq (.w4 18230884190459938 70375227719750 187258467469821302 46373687595832142) (.w4 284086516817397454 175859392302881846 77906534349869874 60449884482897574)) (.seq (.w4 149820749510280882 118155965614854954 181904099312866250 25122068183620970) (.seq (.w4 19352433404478174 211550780457930 253820702391337842 290279520217011406) (.w4 121250627041300518 290838393307104066 27374487459791806 21041201668751370))))))) (.seq (.seq (.seq (.seq (.seq (.w4 147849234800510190 187114594849984386 82973530555097146 29351714215233206) (.w4 122096958891429274 191620977467788678 59463407835223114 189927063804906322)) (.seq (.w4 118295126879573174 54087239598673202 176697417771188230 187393424117143398) (.w4 172619896164916926 121249119510270774 56225972271291578 295063383744644466))) (.seq (.seq (.w4 290278966073426558 123923075900966630 219205825951375034 118858386045211974) (.w4 59744891410390610 29345581001280078 60168220704968078 149820749510280874)) (.seq (.w4 276800890614125354 51724722841125909 38634036224399918 633342434935834) (.w4 18648290802335746 123643245947585026 25826095777874451 20196871126582206)))) (.seq (.seq (.seq (.w4 6692776670593438 173042014022604986 176697387683749458 21041201816474518) (.w4 97183004760244755 172618126669584570 6723915298444162 18651687964968897)) (.seq (.w4 286752836735274266 21041201612789814 146019609046097590 97462856157699774) (.w4 121248952052026670 121675644128527170 97045527029549758 123924793833096854))) (.seq (.seq (.w4 95353374335896382 59886913266978214 189927055214708386 273104723363566774) (.w4 143309661751546018 33989132353347694 287597699580624898 283942145649348714)) (.seq (.w4 122942977252332742 224267028143999286 92824321520241950 181904099255322270) (.seq (.w4 230319998602517866 178105097602665158 122092754097343938 101972644808166038) (.w4 186553336928994982 121706353136046242 27097715322200065 47785297210052358)))))) (.seq (.seq (.seq (.seq (.w4 121249785324703714 161223505382252223 143342628686070530 291546157650483798) (.w4 123923071737072910 101545188291840702 97748106455616918 250169331788747870)) (.seq (.w4 181910958376422038 101972644808170730 59744891422313746 102669803844209350) (.w4 59605158905579190 60026374971917978 172619101634237718 224273273085300002))) (.seq (.seq (.w4 196230998942618566 22447750908316394 138138288102246002 117559434333724570) (.w4 101549126677760702 284087066389452826 290560106098005450 62279394553175962)) (.seq (.w4 254104423789303794 117730020967386418 59744891403176562 189927046624512710) (.seq (.w4 118295126879573174 178110135790800314 120266404222702538 74717592487746) (.w4 118853756224216170 60449283200851538 149820749510280882 182891989032833834))))) (.seq (.seq (.seq (.w4 128564591286359194 255935470325174062 203897608927906322 105488968875974581) (.w4 78608791576712886 183173541318823102 119845227692758014 273101442020218622)) (.seq (.w4 189927063804905262 149820749545147682 86912332380738346 246369599939350518) (.w4 2463462408650810 49187754327868646 148690571860051314 249179895805449294))) (.seq (.seq (.w4 128565566292301566 175851837455797894 64677210444469042 81841097949644454) (.w4 118295655076136598 186554479447575838 187256534849622178 237819256353260354)) (.seq (.w4 10772630590262853 12737780128484650 287604867852210130 226239685277975410) (.seq (.w4 122936594891873782 72270790026399026 183173541318823214 99713406058435582) (.w4 251366734 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1905,1094461580533833747),(1593,60453375305163970156437523),(2096,98741573485325801710563299496588072961717310698535589182603395091),(1394,1138976170846513378149650374801),(1805,4908850739953186553671912736170003),(1448,42374071464121756562554362615086571539),(1689,330788526009192719197640582775234326175763),(1917,15129446999697880153526832514710016424402792927955935237859350324795777043)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64673396603690941 118295655076660902 172619101634238782 52425657209495031) (.w4 173042108633520778 30757082268010098 286196586745103682 186554479447705042)) (.seq (.w4 230283316431229090 231027495703611070 101972644808171074 97040321490388998) (.w4 99716283683636886 172619101634238782 49187758673036914 49047016880411538))) (.seq (.seq (.w4 173042108656458326 222549471875634378 226242180482534678 142505024354459590) (.w4 3449329201776082 44122914160842314 35958542110098590 49048515782967302)) (.seq (.w4 119846207072836182 237780507122278334 62281645203718978 145878630893685378) (.w4 254107125293193534 172760633683676534 175716112344486706 80292710898535730)))) (.seq (.seq (.seq (.w4 186553336928994982 264941931909681314 254140325431545134 139408859807682621) (.w4 92824321661668658 186553336928732830 274548923326074146 42996941270357521)) (.seq (.w4 39055969476351774 12599778447266682 54016345551339842 78106303601793) (.w4 40744973934069246 174027614684906306 21041394859574574 66781787334680259))) (.seq (.seq (.w4 273104723365397214 90432874009693746 161216435869257142 70375211861506) (.w4 60588517575558090 273104723456493370 67485448935771326 118715844611606166)) (.seq (.w4 21044156514241822 67632980154355774 30752071198117858 59744891382733414) (.seq (.w4 69848236153572914 143060767225220374 216026151590906 33706630640370434) (.w4 29347389237691902 273101441910113582 145312597077331698 69842626809631942)))))) (.seq (.seq (.seq (.seq (.w4 67630369729087238 30473993541715778 180497677849396074 237779708400571410) (.w4 274516925816447206 59886006826372402 118152744342062754 216954915202473194)) (.seq (.w4 92677450761177678 96482431007786646 186553336929257134 46658087470567586) (.w4 39340236142084454 258886968578478114 296362435191971410 47503156542905941))) (.seq (.seq (.w4 118721282051998854 37367227114261790 23433488924115582 140526946923380750) (.w4 117870298663027182 90566706483236798 136026427035682690 78044978332898314)) (.seq (.w4 249042658782286850 173181733644208662 273104723415077678 75789343017600974) (.w4 59605158905054886 60026374971917978 172619101634237718 279123665836510498)))) (.seq (.seq (.seq (.w4 118012153055874442 143066325081721354 49053880306827266 297310463182315710) (.w4 197950930453595470 95913283615920190 37369705412107450 11329726567744606)) (.seq (.w4 173042108735619430 80292710898535730 59744891414579882 225535430923324858) (.w4 92822994479153986 59323679633114782 149820749510280850 174027623210488618))) (.seq (.seq (.w4 146443066928071982 296366051616822318 71156902331325 118010817280413466) (.w4 230604973987663926 182190281631927550 175858005112067022 273104723414553782)) (.seq (.w4 72271992426662738 232711260264926162 149821677292819662 59463407835222826) (.seq (.w4 225533631178410570 118291690822240950 119700959865672530 48205508306469462) (.w4 187118949842748274 256746963533238338 34128843073854458 136023570653316038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 117030301957032154 191619534471501618 31039215579765702 118857273807806230) (.w4 104782352267943506 29347539506497190 264662565817884010 59463407835224086)) (.seq (.w4 225533631178410570 189927072395102902 118295126879573174 21043980528587602) (.w4 146443067001609926 122941950811114782 101091301578181278 95637722647694554))) (.seq (.seq (.w4 59886913253346610 216954915194603170 92677450761177678 254108417965754006) (.w4 189927072395102902 118295126879573174 113613257254833550 248898614105672202)) (.seq (.w4 175150851537574138 146297712489203058 227785083321387306 95639019915904626) (.w4 296331240781709910 187114925484213550 260439191331738830 114774671057687430)))) (.seq (.seq (.seq (.w4 59605158905054886 149820749510280858 118155965614854954 264946076561638210) (.w4 22869852616827111 246361379263939082 69878815220502426 173182996474831058)) (.seq (.w4 25305898026603334 297027227235718941 71706697418215358 180220871545130874) (.w4 143061720668509482 107877430270697206 59181924268443654 118713903287306934))) (.seq (.seq (.w4 46660312130197770 134615753469796082 127866616104682098 59885774921204046) (.w4 273104723363432098 20442819358820074 30470505913450510 25227820929319354)) (.seq (.w4 139401107266930562 248618556529903802 182331044896513362 92677459351373774) (.seq (.w4 186553336928470678 278734205768503458 248653504628720242 257902205472937757) (.w4 245659465752186214 121112195955754886 146299683702774658 216528776941077130)))))) (.seq (.seq (.seq (.seq (.w4 11329726567747122 94225722245713202 59744891402651654 172619101634237718) (.w4 29347372057693474 46657378698204478 296326486350307058 93704068385149998)) (.seq (.w4 136023828343096253 65521704134574090 221171142707580862 21041201682646926) (.w4 146300873570190934 217658787310015490 93665241843829522 64677210394006334))) (.seq (.seq (.w4 59886006861368146 59181924268443298 96477362946770770 186553336929257134) (.w4 118715681508495522 181763361921633566 191195582586756150 95071925246822122)) (.seq (.w4 75367292702269670 78605110884245390 59886178689556374 149820749510280866) (.seq (.w4 62279944332448554 284541319356551238 264659902784538613 120264476680062834) (.w4 65373600769579318 255939899472019458 72273190923731826 96477354356574078))))) (.seq (.seq (.seq (.w4 225535447950231214 288582565629199170 128007353593168498 64671777286193486) (.w4 186553336928994982 118152731555074210 173742330152029490 139543992362246039)) (.seq (.w4 105485812039489802 90425900066573239 90707485828812078 30477476759144258) (.w4 100419417276092390 216528781236051862 146578453020610102 72270674062282034))) (.seq (.seq (.w4 186553336928994982 118715681508495522 173743330683063582 128007791734984479) (.w4 12737780128481586 31041393001168898 269446180053385814 183597660810713014)) (.seq (.w4 136167246067600146 122937097416020810 59181924436479282 59744891415890770) (.seq (.w4 172619101634237718 118155965615246626 264946076561638210 212592013205545190) (.w4 186488378 0 0 0))))))))
def a14 : List (Nat × Nat) := [(1805,507615869482311076677924954131),(1950,180358986926056002174703195551978658433349711588343827),(1968,20463163967055913345533403191529996289977564160016),(430,555376716027706159910783716861150106943507),(2105,510091749560881837227723202579),(145,3529411637491254938164345004408851),(1957,1025091429740491930055323394190),(665,596747552310858456470661898259),(1422,378927238581120156750205131533266664031375610588515390609444521598921239635875502983353745427)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139407051452782137 175434560058233734 29347389381348658 239435762750129778) (.w4 53697461510013810 23997393192289686 67624476986507834 189649557322268678)) (.seq (.w4 49192118190937350 71854998480946546 173042014169014446 29347389242151806) (.w4 22449401110139730 127864455645037662 278979080201240910 106188288502468022))) (.seq (.seq (.w4 145735440981101078 100424605350956594 62280781866274878 13765423981463558) (.w4 299146600371787669 143060075802329954 71850952517426838 145597039876441150)) (.seq (.w4 175575297546457990 118151327194352946 58059524731637114 15698703608025134) (.w4 218495897821716662 173042108752924538 80292710898535730 121386979317189934)))) (.seq (.seq (.seq (.w4 58055637890303722 99716236519604862 143032941209782922 211036394473849274) (.w4 139407150383959318 180222821503279050 71849530878138410 145735093027668606)) (.seq (.w4 118858167048671266 101966193716829778 59744891390199814 189927072395102902) (.w4 118295126879573174 181763361921633566 62282173557054518 80328779988410598))) (.seq (.seq (.w4 212025284933783525 118858106919788526 71882499120504402 90849289455738621) (.w4 273104723520067798 189927063804905478 118295126879573174 71397830246205162)) (.seq (.w4 161219163124467598 71850978460372862 213146928354886402 58061453283755378) (.seq (.w4 80296039380489254 181771509322549862 273104723490052362 189927063804905478) (.w4 118295126879573174 224268810745875898 86906342007807031 66359720956858302)))))) (.seq (.seq (.seq (.seq (.w4 278034984995325686 101545879703064638 95216652765962226 59605953579126946) (.w4 59886913064470170 127863708395701922 96480000234160454 178106901489583790)) (.seq (.w4 125608571417463542 247598490010721874 53837481898345790 40604429727499766) (.w4 46374164419117070 187398028332435058 173042009874042918 121249119510532986))) (.seq (.seq (.w4 98727685263524474 273104929422905386 279302029296113670 67773903293978622) (.w4 212868331104701010 145595944643926002 137715465815523666 97469045180796978)) (.seq (.w4 186553336928994982 264941931909681314 178249464519792870 71099983170934) (.w4 25123181465508990 65376899381003118 147852808266385142 287740893876785250)))) (.seq (.seq (.seq (.w4 173321122691226018 59463407859471174 118713894697110354 227369046753087034) (.w4 96480816184497334 178106901489583790 125890046499687158 95247052583802054)) (.seq (.w4 180220266133003457 39904985889708454 54114794839151506 70375249609958) (.w4 272680380530364394 95216807223827030 11900218591349494 96903312095120682))) (.seq (.seq (.w4 173042108706266346 114779756301456250 59605158905054886 60026374971917978) (.w4 172619101634237718 178106914433731874 173886877134951370 352678110270666)) (.seq (.w4 258046009609230218 92960111207456774 209491619235829666 172755612712111562) (.seq (.w4 273106372682519362 189927063804906194 118295126879573174 199884070491329478) (.w4 117871913576104378 247490474661187566 284644626159441350 148548567336290902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126034941531069574 273106458581341062 59744891403045586 172619101634237718) (.w4 187114191048609058 212021036970181479 288449357323502830 212868288054365594)) (.seq (.w4 173464226665404402 59886775721071430 149820749510280866 178249464393306922) (.w4 225954056886982195 258045786339345654 97745924696906618 94089593201166930))) (.seq (.seq (.w4 186553336928994982 178106901594443938 23967454149153738 50455972509843458) (.w4 142505569653555914 230881758977136418 225960151560165666 173319958705013062)) (.seq (.w4 118858085445079854 59886006855867986 149820749510280866 94508846345687850) (.w4 199954438024268562 199921469965801749 97144986616791910 92960111156464714)))) (.seq (.seq (.seq (.w4 124207226733270946 172901276527427922 59886775814394754 149820749510280866) (.w4 178249464393306922 67768065439402790 215683042128497386 175715274920500358)) (.seq (.w4 189927063804906194 118295126879573174 209490815988995014 215683183952696883) (.w4 209493852668628186 114774533711924530 186553336928994982 178106901594443938))) (.seq (.seq (.w4 225957844164381310 54114498556923734 143447620409562946 100137723182128710) (.w4 57632338837310038 148134588361937006 273106458558533118 189927063804906194)) (.seq (.w4 118295126879573174 54119274544567238 123922311396361831 97749214568450886) (.seq (.w4 101972644808169458 97040321490390290 186553336928470678 178106901594443938) (.w4 96760610866432634 128567687977309790 149258203117584698 99715390526000646)))))) (.seq (.seq (.seq (.seq (.w4 117730020967386418 186553336928994982 199815659173253282 54119661032378197) (.w4 22309904852389306 57675271338400822 237217024510332417 67766455705601402)) (.seq (.w4 122515361695603878 215686697129151194 59886775814394754 149820749510280866) (.w4 178249464393306922 206854633855453990 206817594057890077 286230577287864262))) (.seq (.seq (.w4 110693983877008073 212865788378942170 286193906787096562 30612162599917106) (.w4 178244709928602358 97469045233750982 186553336928994982 264941931909681314)) (.seq (.w4 62664048752924902 295767466297853918 118295552004791150 61715534234324274) (.seq (.w4 59744891382728602 118713903287306934 172619101662550282 92677450761177678) (.w4 27488021604009622 258752995741990926 173464321232805654 4859070609298246))))) (.seq (.seq (.seq (.w4 37655612530167850 216954915121074242 92677450761177678 96482431007786646) (.w4 186553336929257134 143063266993967266 139400574683750547 114212154819415458)) (.seq (.w4 146299666532475106 296225563010994218 224972343436445029 101546352126921238) (.w4 296189940630358314 146299666456970858 295764197886205678 216952557083762018))) (.seq (.seq (.w4 175859439673350614 96056447617012534 59744891422313566 92818179659336266) (.w4 60168220527363742 149820749510280874 224268960933155626 174028507890915594)) (.seq (.w4 181766900808089650 11048041259008634 254105368494936106 120684579441319506) (.seq (.w4 101546553938745398 273104723341679010 99716133371972434 215258518070071338) (.w4 294634432252543858 223984883370229766 35754030 0))))))))
def a15 : List (Nat × Nat) := [(510,46955356655718485666466907771176573051768987295763),(1805,60453375305163969284022291),(676,64306292866903046417539541826573705235),(384,345761282724359522958435442254637766811667),(1605,2698718238612653532647698894722825730912313361),(1488,42374030938927813191244936280155889683),(1912,23204148715956311268433179097150866019304642183187),(1419,1557204060232031738096442694861640665006298674171671486483),(158,61964827817664926351630355),(2101,4315500484277663420757546053934517205696929804),(2084,2297254459094656247193823834970858943710126097),(1979,510091749560881837222824255507),(2104,1846855499398365538862433160295746580632110113144882912660721584439315),(272,29842763871520740526692460238935219967723809091607216249774230553851424648246969898205194)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 69878815386567745 247070160604699170 278873074918557570 175575297546587426) (.w4 60168220537457970 29350649117738666 11048041055721478 181766900766283034)) (.seq (.w4 59744891372901558 191195582350691890 125608571417463570 123505659766480466) (.w4 65374627251948402 101545836715903886 178390275016170350 118859391199942386))) (.seq (.seq (.w4 104782210496530382 96477388717362022 225535598274086574 11474007289042950) (.w4 122937239240906042 211662446988610 270710330689001694 145594737792584266)) (.seq (.w4 59886913099465042 149820749510280866 4859147867722538 145311510457425490) (.w4 247105392157462002 120403680907823469 245659272421902802 98025728731318202)))) (.seq (.seq (.seq (.w4 18226035281697646 270710330734084102 121389126726520894 190070421286625006) (.w4 11892667810382138 125614811870987566 118858167049457698 61716010786823762)) (.seq (.w4 88737191974210386 59323679633376934 60307858524276370 172619101634237718) (.w4 224268810614279458 181763361921637430 141901281931625082 62560577434099774))) (.seq (.seq (.w4 292101501172514838 173604985566861194 187114113827671346 286020232205243210) (.w4 270009202076911346 33989686164660286 139542167012442114 213148994338365378)) (.seq (.w4 146865133400167534 118855701791578034 59886006855867986 59181924258350754) (.seq (.w4 172619101634237718 99713406210477346 187114959843692614 62562071175333462) (.w4 49047016906235886 146724395961489322 59886006975927334 149820749510280866)))))) (.seq (.seq (.seq (.seq (.w4 99719393295012650 187114959843692614 207661155759462819 118293391661534010) (.w4 59886913253346610 60026374971917986 192887317432863506 272683254074248274)) (.seq (.w4 182327188036848354 147143936904990794 128004720744274338 11470253487624262) (.w4 173744898405237074 225537372122322118 118859653183111802 59886006851673682))) (.seq (.seq (.w4 149820749510280866 224308457452409642 69180818672391621 280562186761211562) (.w4 127016465950121666 263112778315534034 11751943475108682 97469045233746218)) (.seq (.w4 59744891415890738 177827316355241262 60168220582155570 122517406219568810) (.w4 246363406592024707 140949155252866034 65091099192271134 44404750001309614)))) (.seq (.seq (.seq (.w4 176276773052811082 40892802494303806 9927303699567822 146582588943696694) (.w4 292807009674141854 273106458581341062 59887093481540306 192042124867602082)) (.seq (.w4 190915829813022062 60026374971919650 29347505256601866 219621732393258406) (.w4 189927063804904218 118295126879573174 199362152442205114 22449079219820067))) (.seq (.seq (.w4 146582588943175806 190775088134559266 54403016350076314 205687854264025178) (.w4 8515114136044182 223563486674885846 128006138155042634 187392217009953662)) (.seq (.w4 172619896268987530 175434560058757950 118575025629240914 119838500928717634) (.seq (.w4 118008480875878374 173042018473942510 131350084663840022 75367667595025114) (.w4 172900022586903474 89900101627876150 89869152008345489 12314708731039398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 18366987615407818 8797138858738134 44404036933582862 173042108669039506) (.w4 77900173596495154 118152847468858778 22694099339119894 23155613995827922)) (.seq (.w4 56367367688750906 8233446064590394 5844653910857622 280568027956184366) (.w4 173604964119942022 120969693233091382 121952815405927834 194573149007844978))) (.seq (.seq (.w4 177827316421168526 60168220582155570 118858231522330282 59886913177722450) (.w4 22694099584878242 23014897982309074 44123206201706298 187392268704484942)) (.seq (.w4 147848805433021266 173604977007333462 190775088116208438 50032952373057515) (.w4 124062099648089570 173181274142605594 131769333828883270 215259974890755922)))) (.seq (.seq (.seq (.w4 127019648443418442 11470253486833714 16537215396417034 44121213336880078) (.w4 273106376976827630 46658169175475010 132645394277240331 174025763543651534)) (.seq (.w4 117029795254304934 122517805602640774 122095709055943490 202173123790312778) (.w4 190915829813021410 60026374971919650 59886913164482826 273104723526092450))) (.seq (.seq (.w4 37507990243413247 18373064909718142 352112202285526 175857210613105902) (.w4 49018654111109942 189649931211834942 147429002313007742 173042014169009850)) (.seq (.w4 215439221281330046 189227301928371557 273101407789714946 37507990243410087) (.seq (.w4 49328668033483390 176275059227558138 46661051011766482 175860053956694866) (.w4 190771488735040310 9050229485669742 189222916996923410 22453348417344402)))))) (.seq (.seq (.seq (.seq (.w4 148975143411585874 121952605164605526 194572569211377266 173042108767210894) (.w4 59886913253346610 191901387379246754 118295685251404802 225533656949000886)) (.seq (.w4 135574322525574074 137152339639605558 269586260277665326 356033469678542) (.w4 176275707808646970 40885982092660258 10203770863031502 137856581188649194))) (.seq (.seq (.w4 186552907649322650 59744891569771318 292843267842053050 198798580867597509) (.w4 50033295989736538 44688174790017042 53696731314717934 37367806870362370)) (.seq (.w4 174023328169661646 132508393411511094 12596325193816906 273106449991406470) (.seq (.w4 177684852233012902 127051663226115374 184444705613089481 79734395182976282) (.w4 64672503162801066 110695886584875730 206215917525860642 22448774184376146))))) (.seq (.seq (.seq (.w4 136445306483443314 34270138949770074 74670162118010 69174462012915722) (.w4 117869650141185254 187392848480375698 8233446026052910 132790293608860082)) (.seq (.w4 273106376979582490 120969693125215910 118295685251404802 225533656949000886) (.w4 29352702115648442 223036726323482139 127019596897390421 118856092691273922))) (.seq (.seq (.w4 59744891410390610 190915829813026154 183453147930757814 191056563048616898) (.w4 60307858544335078 172619101634237718 222861765354556706 130397288133893826)) (.seq (.w4 118853154672025610 292845350889004626 6967860784333017 187393174780187538) (.seq (.w4 146582588926923602 173042035641357190 161220966976622107 352679142688238) (.w4 222863192377853166 46655677948433614 9802578 0))))))))
def a16 : List (Nat × Nat) := [(2032,1025081455991889731759402909855),(673,64306576909780061624402773262966980627),(1593,7379562415181147938835),(1584,145080507206663419007860893),(764,7084324432511421128723),(2080,36540373432839187853394978639011627703553713487891),(902,37222562563482685432977506286745002003),(74,49736194268581560823956655962610917625101511751702146788516255914694659438916220378832912)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292808323820228041 12596350963752970 175716035037695514 177684852431719730) (.w4 84908826630886702 66922838506408190 33710272852859510 128001362018763306)) (.seq (.w4 212577287737318 253824318970200370 118297708152426102 59886423627074866) (.w4 59322910839342754 191900987947681426 212275063969090926 12878526129701746))) (.seq (.seq (.w4 173177537409745867 34132844927619906 71530871067050538 10769164610111298) (.w4 130401793572411526 44408057197170794 253825371007680522 63831252109692238)) (.seq (.w4 72273981096529182 29347458024150358 191758553949474242 181205050436293966) (.w4 292807456460052082 59744891375652142 177827316496928050 60168220582155570)))) (.seq (.seq (.seq (.w4 34169447904511658 273104933717085813 212584923232378615 1759749048834022) (.w4 131241498461274250 13582698832134698 34269812505641482 44121213336880650)) (.seq (.w4 174023328297190638 34134920626904822 175434560058233734 29347458024148410) (.w4 191758553949474242 121814152537248770 177687961966679666 118291690822240950))) (.seq (.seq (.w4 118721007202145214 118854632185464622 25125972104027730 176420873643301394) (.w4 47787934410806174 146723090245026098 175859340874027086 273106449991406378)) (.seq (.w4 296783904566088634 19493759342546529 54395273374795258 123643245950599946) (.seq (.w4 49159735078224706 20483470227604998 189508819963940958 353198947243214) (.w4 296750304967727634 118151069449522510 72270673969091462 190775517537570234)))))) (.seq (.seq (.seq (.seq (.w4 101970480147399490 25160603721600306 4855497146565101 19500098679802738) (.w4 352077813717522 46659856933258478 199222425419191122 123782145136984778)) (.seq (.w4 181345783684858826 194575747487174022 219629786371660742 273104723414553478) (.w4 104782210534016814 191758601068545702 177827316421301550 60026374971921714))) (.seq (.seq (.w4 225537256246414746 102674841963533242 186553336929519286 118715681508495522) (.w4 292847614198615026 118573320442677189 18507042203145243 259731749872271438)) (.seq (.w4 172616477347091482 64677210394006322 191760250459326414 139506120267861290) (.w4 177684736232855410 86914368056691998 18506994772942038 34135401504640390)))) (.seq (.seq (.seq (.w4 176842042157501718 11759137405996598 147145517458464550 173042009874046094) (.w4 70300349225309050 118572229552706490 42996829738538975 54396364283255426)) (.seq (.w4 181058789507141482 139122896373482742 37367046809392018 175434560060986574) (.w4 11751964839316786 139162753665277522 220891158084126573 20336569215162142))) (.seq (.seq (.w4 189785450105471546 212447501546755338 64250320708767602 172760633577248958) (.w4 64672503162671926 67485448935770062 191760692717094550 118715763130832174)) (.seq (.w4 67773714310431554 118295685251404802 225533656949000886 11756891114771386) (.seq (.w4 50039707391336018 13582479939278354 43418019833381978 53691362545565698) (.w4 225251705216500966 37367046809392018 173042018463978702 174022799967196026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 273101454795015470 139653128559723614 190773322649900914 15133438729620766) (.w4 65374605710002506 1196739155662542 189366201404165426 175856772560131346)) (.seq (.w4 239429689806361470 147429088459948914 16537215563137518 352464389603438) (.w4 189508819963150370 139122604468279190 172760960099098406 64674234032132914))) (.seq (.seq (.w4 59322910834230950 190775088040838802 118715810309412174 118152731657175874) (.w4 11751964720698194 233558218225851986 62142045791653198 123498763237134226)) (.seq (.w4 53411408036824566 71204165977038 176275059268321290 139123519222387918) (.w4 175851876110500958 118858171346129718 123640089046097490 118150017085543726)))) (.seq (.seq (.seq (.w4 67771661249090386 96481374556328962 177687961789597358 59887540174397270) (.w4 31039094196373154 63831252161466246 191760692916325682 211180867386445086)) (.seq (.w4 21079044617863766 212303031641380837 18370599584465494 352889557418454) (.w4 57077613709559022 139123502060868814 118155682198914350 64674156722590598))) (.seq (.seq (.w4 120969693125215910 118572229550607770 177827316305698646 60168220582155570) (.w4 215017120441108138 238762461153924625 125046918449005658 44689678028570642)) (.seq (.w4 176277301316879598 208226424785411878 126739827047728262 11896103896944118) (.seq (.w4 173042108506243406 208264632888529786 17387167930849253 140949099263630170) (.w4 44126728075149314 143485784417961198 4855497070416786 46660196400038214)))))) (.seq (.seq (.seq (.seq (.w4 147286315019211602 175858052456452166 172901276690617130 70306709928219446) (.w4 190771488735037146 29347389241101678 177827316305698646 60168220582155570)) (.seq (.w4 215017120441108138 139545589862177089 273104723460948046 118152740149724974) (.w4 139549635829334095 202311426003637710 53270807983758638 233131651608806146))) (.seq (.seq (.w4 117874443300176406 176701304830885966 187399462841159618 175859340784504374) (.w4 175716108049519402 123640089046093106 118717494033976686 12599610948125506)) (.seq (.w4 138944128236454222 161221920527948614 50174553178838646 27375101521888750) (.seq (.w4 44404024048680962 118858171346129798 29347389242154578 20196419227848126) (.w4 264520445133521770 128145745921645382 176279423090496786 64250320708768670))))) (.seq (.seq (.seq (.w4 173042108553959614 72270674062282034 190775517537570234 118152898925366574) (.w4 127445292700570527 33714460445579122 50033742855733994 161216105208677802)) (.seq (.w4 24424832808195310 18367872206963074 27374560364528590 351863048306702) (.w4 44404041269314802 225255729609246202 173323583645746214 175716108049519430))) (.seq (.seq (.w4 123640089046093106 29347389239661498 176699513775263166 11756891048182878) (.w4 279123017440231782 183459680604593394 191056563048616898 211841955499454)) (.seq (.w4 20478243252404898 245661621903495042 138843315612620050 39341520524611130) (.seq (.w4 11752621969311022 172760556372164966 118858167048934214 59886006821133906) (.w4 120969693184722594 31821210 0 0))))))))
def a17 : List (Nat × Nat) := [(1803,10684759425992604365015154338169037570316284317940732455233205438740037651),(138,703197093815608686402750095379),(1981,7526974222785304862739),(2108,170322528490700200606796935545974365670838688734797986246114541587),(2080,58034785751132462375084051),(1286,1020119116331662347376031637644),(1527,4315539961850616867299242789264358341903491091),(242,490973790190357698889162263874969382307216418066323171368898617559736621092670085394862424083)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 282249928507851721 110693094870943622 264941605604104158 96481374556328962) (.w4 177968152571086510 224271018277804298 189927080985299814 118295126879573174)) (.seq (.w4 62138373576754123 238910404534963502 97188338951591034 175712397150066926) (.w4 97462856276577586 65233649122085882 118575107123250838 177827316345671102))) (.seq (.seq (.w4 60168220582155570 224587269649270442 57776220142112885 71567012345089474) (.w4 143488043650320906 118432492809294310 54395432288584030 176275059227558666)) (.seq (.w4 147287092334367950 175855097356816454 118858171343901502 59887303908335186) (.w4 59463407810184866 29347389241103662 123780689298132266 292810905188895522)))) (.seq (.seq (.seq (.w4 177827316489325554 60026374971921714 177687961899439198 60449884636124470) (.w4 149820749510280882 23820862617621290 30329600933697710 53833706501249518)) (.seq (.w4 50173659789067766 27375101521888750 351845868830726 44404024089838826) (.w4 46655677949744018 125756442885428050 11751943317949946 172760556372164966))) (.seq (.seq (.w4 175716108049519430 118715844810837298 108826159560459074 260723183048396206) (.w4 143449458596579862 254246540020486630 245657296687139350 11475484866970862)) (.seq (.w4 147285627869140174 110691076148367430 282251101123578658 118858089742147714) (.seq (.w4 114773627278138962 264941652631684774 190915829813024046 122513815472900790) (.w4 177687961899439198 60449884636124470 149820749510280882 107597432762733354)))))) (.seq (.seq (.seq (.seq (.w4 31039529113526403 173042018561492314 245664413550419751 231169886770103778) (.w4 118013918220060150 202173183852744506 194571525626464034 127300865869159366)) (.seq (.w4 7107580323368790 129408466324488498 175434572943399010 64677210394006402) (.w4 59744891382729554 191901417444412858 190915829813022062 118713903287306934))) (.seq (.seq (.w4 7671238958843402 44402688363266518 176275050637362578 174027726308054222) (.w4 122517264439381838 177687961899439198 60307858544334134 172619101634237718)) (.seq (.w4 50032869720558882 65379343074788154 43001369592663874 175434577238361222) (.w4 39336512507546930 137998529856996390 138134203569083694 47786636149497426)))) (.seq (.seq (.seq (.w4 119840404562314530 119134707073358210 137434342853247654 138699855167162086) (.w4 127297807805383014 67769316164436306 23011324569657174 493906252596314)) (.seq (.w4 44543425802469378 176275059268846822 137856581221553358 122515267226378370) (.w4 192043185713779806 177968376031417678 192182462923215806 173604981302302950))) (.seq (.seq (.w4 72277034765194038 59322910834230950 60307858544330386 189927072395102902) (.w4 118295126879573174 26674114717785450 173604985548508246 152491093851671639)) (.seq (.w4 153197418404188394 154041877694845194 154745586612113698 155308553745928498) (.seq (.w4 156575225501782346 155449377135858026 84515449621909870 216105559496788326) (.w4 158545417191230550 158967621098213594 159812028823310542 161078644744720570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259309812435322630 162348245614267310 161926694695538550 95352678551197854) (.w4 29770391982902830 129980130738372870 173604985594778430 149960374565146814)) (.seq (.w4 154186252987995302 103233922068452150 59886676863420314 188100478697801378) (.w4 200766908394706134 258043539962004486 60449884598111642 92962821381359282))) (.seq (.seq (.w4 60026374971921410 164034527139271958 166567887831503434 168538268504887946) (.w4 169242668929716906 171493850252382934 172902333238678926 149820749494291746)) (.seq (.w4 178249142324368170 261003507020272462 144331729741222782 145176073049543498) (.w4 62419031528804014 242844011608083790 61294919339151378 10348034445612490)))) (.seq (.seq (.seq (.w4 64677210394003026 26637729780009586 142919892283884338 103516835856717254) (.w4 173462989679037162 59886775723692870 92962847162304162 96481383146525698)) (.seq (.w4 49329325095585454 122519858477203466 173744834029622366 191337887652452102) (.w4 60307858544336122 172619101634237718 171106031861042466 144752756686789365))) (.seq (.seq (.w4 125476170450537414 94232082890948926 187960643093071526 258043539962004858) (.w4 144331734055325082 172760543516627786 60449884670334270 149820749510280882)) (.seq (.w4 145175119542686506 190175644766114558 269169352324744938 61717501209676506) (.seq (.w4 123639706789546610 102673836929258590 100137559846880950 180222439243059966) (.w4 144190859091579846 60026374971921722 118295135523116310 172619101634237230)))))) (.seq (.seq (.seq (.seq (.w4 139228674069306618 120683364846339826 123501507597894390 67768100768260102) (.w4 171070039994076918 175716052215336990 72271674789662002 137578980198909606)) (.seq (.w4 191197313379666514 27375273344699062 122519858477203466 173744834029622366) (.w4 191337887652452102 60307858544336122 172619101634237718 171108445632662818))) (.seq (.seq (.w4 115760834268434449 97748467258953154 9363456171379322 273104723374448886) (.w4 96481383146525698 207382485205845678 186552812997514034 242741018323390626)) (.seq (.w4 139263346087107265 125470359455079298 173464243659800862 237111518882762034) (.w4 118435014024692053 205835605549059290 142926154431924858 242705417270269382)))) (.seq (.seq (.seq (.w4 101972644808168322 59744891403176658 187675246810827462 187118623375561950) (.w4 44402688325518714 180217405527366822 60168220650050502 178249627590395562)) (.seq (.w4 207381089447383046 261003511323890482 189927080985299814 118295126879573174) (.w4 247490655233678067 144610649151706894 186551507394429246 101966193910943026))) (.seq (.seq (.w4 173744833950190194 258043539962004858 97151987479940506 285071717678910186) (.w4 99997363566746354 180219952415445758 191337020073907146 144193521998697786)) (.seq (.w4 59886676866569090 60307858544330402 189927072395102902 118295135523118442) (.seq (.w4 172619101634237230 19461359241727814 130010221307429710 69179354029561285) (.w4 36932886 0 0 0))))))))
def a18 : List (Nat × Nat) := [(441,1025091429740437886859794923665),(645,381673167528543349483828139397382808077899636751483039),(1993,27589166388539587377344553065798090175898923982862),(1593,864785697327292435),(789,6369298132478818215007502050230291),(1024,900825490134417427),(923,703207976509384641629382877203),(281,23804805110532721137950719498312790373213149157769186447581261)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142919802077513545 100564449592020526 39337865319219486 97469045233749390) (.w4 190912226223393586 129972189385786670 176275059227558106 173042108656586138)) (.seq (.w4 40889662897853646 145176541201239726 52566330246334035 173604985545622410) (.w4 73819280345302487 119980983261268122 246787332732816718 173607072803652078))) (.seq (.seq (.w4 74663060841892234 192179516452963990 13581728162977106 7674159558754306) (.w4 16543224280977222 122517363101204490 175856914230612818 173042563895596238)) (.seq (.w4 268883333171841118 60307858544332802 172902848668046614 149820749494291746) (.w4 53552311974466346 273529083377550346 120544259491436246 173322466849916998)))) (.seq (.seq (.seq (.w4 8797516883891010 123920606237492242 229900543594927514 129974062129157162) (.w4 56932727213588698 177827316496928050 60026374971921714 145174754409254878)) (.seq (.w4 176275059227558666 60449884677672346 172760543516624562 175856914230612818) (.w4 190774074424103734 117874490774720326 59744891449705270 172619101634237718))) (.seq (.seq (.w4 3172869579181346 40889534075831194 119840524761860167 17240872878542134) (.w4 32302932348967642 190066225103439802 125467524558553366 52567726286375006)) (.seq (.w4 144610760918112646 173322252069439058 70306709928219458 59744891410384602) (.w4 192178846438197322 190915829813024082 46656309249378998 18366746914521338))))) (.seq (.seq (.seq (.seq (.w4 352077917654314 268882710436054254 189927080985299814 172758877037205254) (.w4 174027172268283062 144472750706856838 144190979350664494 224269618199727942)) (.seq (.w4 140387171717644759 118149175338406938 5987410015355234 40751016964198366) (.w4 144616580447142950 16545268501777710 273104723416780830 59744891372898254))) (.seq (.seq (.w4 190915829813022062 54396871108922038 634514857985234 7674159628092662) (.w4 122517363101204490 60307858544336346 118295135523116310 172619101634237230)) (.seq (.w4 187397246571189074 177685483715235850 264945165987418114 171912369116578907) (.w4 104081301998210470 169523486762013382 170930870234059526 194152598718976770)))) (.seq (.seq (.seq (.w4 168854953625326302 139264162155403593 105943883227138986 156434530964279653) (.w4 155872452888170902 155308678300504482 155027233388171706 154745792770937306)) (.seq (.w4 154464352153702910 154042178343080474 153760742020682302 153057093233349222) (.w4 152212694072103554 151790515966120606 170648995808088766 151087451180699854))) (.seq (.seq (.w4 165581939493638406 68611632395000070 150381603407202106 127725539214165834) (.w4 132223185999302126 150101116348994370 104783765390430374 123639689609153550)) (.seq (.w4 192042167798534542 162909000895237486 177967667227333498 1338125156291242) (.seq (.w4 71745322811410 37370744554849510 223002963476550986 44402688320671342) (.w4 175856802541147026 177827316417106742 60026374971921714 118854632185465682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 190774074286087762 144193762520535046 189927080985299814 172758877037205254) (.w4 137576162784253110 186798774099974374 206958073893685466 262831543963291050)) (.seq (.w4 144893026089900414 141656042350119194 71568481227967654 15552310766928758) (.w4 173604985545622322 73679577809487662 123639689609152790 18367902260725038))) (.seq (.seq (.w4 71951452276206 39339506102371558 67766997000850370 12455450322864930) (.w4 118715689949662494 129977876006507002 176275059227558106 60449884677672346)) (.seq (.w4 173042108656584370 144332116271109326 39203475911021498 96481374556328962) (.w4 172902333134735022 59886913133286190 149820749510280866 224268814904267562)))) (.seq (.seq (.seq (.w4 120544262676520530 65517082624722426 90432733359705254 118433094107600502) (.w4 175716043573887330 65939015907608970 46658250573940382 118572963891447306)) (.seq (.w4 105906160533835198 59886913206685710 118720405922449058 352077917652870) (.w4 268882710436054254 174023744801147750 144472750706856838 137576317397964078))) (.seq (.seq (.w4 39200331960229226 144191383108785154 189927072395102902 118295135538845446) (.w4 172619101634237230 120682871071083459 275495813337255902 90850298840285786)) (.seq (.w4 127725032556796742 125467524566688014 118714139547864002 144608969763262970) (.seq (.w4 129972266852224074 71487602098394 176275059268321290 144470770727851214) (.w4 191059346111796226 190915829810926894 207380887556395962 172760633764550886)))))) (.seq (.seq (.seq (.seq (.w4 273104723414553394 114773627278134098 109145055453841062 60168220528150198) (.w4 149820749510280874 196512804575974186 123921113112709342 43418750225029830)) (.seq (.w4 103661035037589514 130399117872532890 130115800278832326 175716107897343630) (.w4 59744891415895634 92818179659336266 186553336928732830 178106901594443938))) (.seq (.seq (.w4 271242323541300170 267195621589325178 59744891410388978 189927072395102902) (.w4 118295126879573174 48455725583373254 147989736100004446 143485651205691454)) (.seq (.w4 6970184339754102 49328723781944434 258045781975957514 98167248013432030) (.w4 145596915382291518 175434572943396986 59886951759156098 121248956315010722)))) (.seq (.seq (.seq (.w4 149820749537545626 48522094696534826 44408374850553209 148837768802665054) (.w4 123922938482593850 97748467258957342 219201526524087046 273104723423595930)) (.seq (.w4 189927063804906322 118295126879573174 187114997308037350 8937076603981882) (.w4 77761613512114806 9220695755660218 187111940441051002 59329185887359806))) (.seq (.seq (.w4 59744891387971218 172619101634237718 121250786040941858 118010755889206666) (.w4 266490697147418802 120401894358581478 75789514905293630 186553336928994982)) (.seq (.w4 264941931909681314 8133510805917046 271701278498951137 172619896203707718) (.seq (.w4 113226120601342774 59324164964681382 60307858525980306 121247160897308498) (.w4 89019109317314723 77761725204859058 8135924447248614 0))))))))
def a19 : List (Nat × Nat) := [(373,94905362875725504475029523),(529,10552109610748403245075),(1882,105564660318227),(1396,345760950316025281900781734415758660984851),(1593,40213568945403170738652103556073259027),(344,22107832881255509476020219709478537933459112173587),(1575,1135020369217814547),(57,621143508909088339395906269012932360691311535169243887058745713863980003638681622979818749318145314881262287997242790755951939149843)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 258749559656480997 59463407835225322 179939572682790282 221740191566859514) (.w4 59886913165006754 149820749510280866 8135675338625834 78323128917363241)) (.seq (.w4 271697975694266338 92121020623295686 59181924283255954 65937353744255286) (.w4 121249033502918302 101972588976475386 91382308741908134 13301726447733178))) (.seq (.seq (.w4 15416233397913366 359435096228250 49335140552343554 196966025753593202) (.w4 187679176659241138 145456173632525538 175993627244044006 118858089739256038)) (.seq (.w4 113225283005128274 120824939842046990 92824321648299294 122377166792754846) (.w4 95352631383103578 221740191622434042 59886913165006754 149820749510280866)))) (.seq (.seq (.seq (.w4 219382645359973162 146015425579126321 128110034577591922 130397786243009214) (.w4 96800542114387142 47645349975623749 56090290890637567 49049812863093214)) (.seq (.w4 145461082823920034 272962319379792126 119698223880536670 208650918045750254) (.w4 194572530556143194 271275075888813098 258889592773220510 292529365925566546))) (.seq (.seq (.w4 92121020623291746 62983137848264494 97040321490389970 189927046624513038) (.w4 118295126879573174 178249464393174378 196546746686180726 205833087599484266)) (.seq (.w4 299565454215154326 97042962978902142 186553337127701810 196543512568991906) (.seq (.w4 71864556952938 21328088424585030 122655368979219786 226806341812951098) (.w4 116888718362613102 94651688510491378 149256626975744122 227365864310511962)))))) (.seq (.seq (.seq (.seq (.w4 196542864038761630 273104723414422318 113225282974713502 189927063804906322) (.w4 118295126879573174 130220323664502122 146551838034432842 91379706071683914)) (.seq (.w4 120545809973840218 211739764039288166 101403106377668862 1901100744901958) (.w4 127867904652287334 40892317162082338 216953605194979934 175859439673350614))) (.seq (.seq (.w4 118858089739916090 59886878734223930 59181924268443298 96477362946771534) (.w4 186553336929257134 120826743833825442 9646408508578058 215651827531194490)) (.seq (.w4 116889190862228190 59886913253346610 149820749510280866 146971829990396714) (.seq (.w4 146268357322937162 223178941280752838 226805272243673189 225540752187921774) (.w4 97081768123370182 218358270059286173 112242177905593590 7670405828510510))))) (.seq (.seq (.seq (.w4 93379334267931926 92960849872882562 94653599559650022 132652949208373154) (.w4 187115793071412170 288164077013372498 173180440925114034 103234403264172866)) (.seq (.w4 186553336928994982 264941931909681314 9640833748077255 9362875283250770) (.w4 125861163931602546 223182806664937738 273105079744400893 9362905428233898))) (.seq (.seq (.w4 130786671081361038 208364701338501386 187117300642286202 132758490566957118) (.w4 260859784387824250 133071364841606606 257382016326769810 218354498960428533)) (.seq (.w4 190214569128304762 59885684892699334 149820749510280866 108406012969554730) (.seq (.w4 197527145914895426 59744891379192642 172619101634237718 95390272474778914) (.w4 251851236553458321 37789465410476238 145706206271833698 28366324208307078))))))) (.seq (.seq (.seq (.seq (.seq (.w4 67911393804878730 127861994724067990 118295655157272614 227365112718365638) (.w4 99014090974893238 273101403251480734 43144701207026679 258745874542298230)) (.seq (.w4 31877906645063794 67911393805143050 128143469701040790 187115797374898282) (.w4 271279409406614518 99010942689155462 175858430426155462 175434560058889026))) (.seq (.seq (.w4 70306709928219522 96477371536968530 186553336929257134 118574944020140194) (.w4 61294876459078598 145877256527191031 353349152313251 148831249042309726)) (.seq (.w4 196265980451818910 98308874524626830 215686697129544274 189927063804906098) (.w4 118295126879573174 61294876459078598 247527793748544130 256220158950708949)))) (.seq (.seq (.seq (.w4 178810146632308358 99009813055739766 226384090672335302 180078167076966546) (.w4 204425499181388886 121391918597737090 173321917081000950 113225283173684034)) (.seq (.w4 59887050525707058 149820749510280866 217482290908959530 183736542776200438) (.w4 74491954744071466 236480404360863050 46515189506448414 237361670518542106))) (.seq (.seq (.w4 59181924384708226 187114925356943150 70304377723228226 273104723309037222) (.w4 123504826709674438 116748938618276322 183738402625227430 172619101643674922)) (.seq (.w4 70301186743930162 59744891404881042 225533631178410570 37370267988068806) (.seq (.w4 146443066928078014 49048730583472167 141800237240620874 146299189760954138) (.w4 263956928478612135 89018542571722026 173467018288373062 113225454803815730)))))) (.seq (.seq (.seq (.seq (.w4 10066632477181850 37372041728171602 57492713679950674 197674072595700922) (.w4 146443066928989322 216954915196963634 92677450761177678 96482431007786646)) (.seq (.w4 59886913054901934 149820749510280866 135995663108346666 193591632987752794) (.w4 121810407315806082 47500657060156426 173042108735489322 217513385351122226))) (.seq (.seq (.w4 174023044855566202 258886917038870562 100844442940546642 92822994508912942) (.w4 59323679633114782 60168220682028690 59744891410384554 146443066928989322)) (.seq (.w4 149820749510286326 111929552599585578 67207757940721582 197815561675675110) (.seq (.w4 63685652722032398 116748938772548066 139402872567831894 10063870850307762) (.w4 40890272901176510 264661281542181714 146444458564195526 92121020623295298))))) (.seq (.seq (.seq (.w4 101967765687175118 75790429635545906 92677695574443686 60449884482373270) (.w4 59463407835219634 189927072395102902 118295126879573174 251856656833648906)) (.seq (.w4 69566142655700330 183876533123355702 196686457677616230 70306709928217890) (.w4 59323679633376934 60026374971917970 226801149196700970 184156934331473239))) (.seq (.seq (.w4 110411486892328810 266916706235520266 204004506422681810 173465536681809650) (.w4 113225454972374322 59886676839566130 59181924244981410 96477388717362022)) (.seq (.w4 186553336929257134 88034909047034018 145739508378045818 228774509481791026) (.seq (.w4 492604864792138 28359417825526546 143067699269144474 263958770900208710) (.w4 172760753868576042 167482178 0 0))))))))
def a20 : List (Nat × Nat) := [(869,557138609283535474338553913363),(687,557138609505094581401103360019),(63,39879436336447668648747043764360699923),(2078,918844285615570963),(1371,1008918480139583507),(1561,5132048860712638872520496612376595),(1611,1135019269706186771),(938,702640713216811027),(1551,7379400270195359735827),(1585,7600761199080277008403),(1550,1008892088101888019),(1480,9297861653864642764819),(1828,4158389193731632157179636060487699),(689,5152227267333026139956009236799507),(1797,18270777706586373942532488160383992344255926853651),(1000,4219253766700639278154179299311635),(1789,2832473704988879109331808874060150470925869075),(1452,38387084481910622260551699),(681,12756542071700365654630315904352840132865949146779270854729747),(1545,345761116469472761533689648396386781356051),(1877,64305745236890476249758629437934993427),(1449,17363413830414196792355998268340126909203248727251135451645397724316252955013072952638148086570614803),(1277,7710804631633848484080829304377734988989442103769973448368965843395624417506439192595)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 113228667515245557 59323679633376934 149820749510280850 226801149096825642) (.w4 204004497833890807 264240121408724322 146019046189761598 96479982957563950)) (.seq (.w4 186553336929257134 225535435170189474 116745528487513466 8376567306456302) (.w4 226807681811677470 69564991768435702 183876532970263606 196686457677616230))) (.seq (.seq (.w4 70306709928217890 92677459351374994 60168220527101590 226805345280132778) (.w4 40470688926963367 173745791804703954 43707651159137603 49750708576650362)) (.seq (.w4 234687057017898358 146726873937020142 187256955770703958 8379367539675982) (.w4 265507162445384950 226801149189235082 175434560060988406 118579419469648770)))) (.seq (.seq (.seq (.w4 94648809790606022 133354480432778938 251853796426719230 211369533868742) (.w4 253265401965778646 22589816467953034 235532083238474754 2893019212488458)) (.seq (.w4 125609456219652390 173464243786420262 113226120692305202 108580795535526738) (.w4 60449283186951830 60168220533393074 227365112718231210 59463407835225322))) (.seq (.seq (.w4 149818666448000278 108411583638475562 202597157309974330 235531202793510442) (.w4 258890520506211874 187114332626288918 221734599498080010 70306709928220990)) (.seq (.w4 59886878734224530 60026374971917986 172619101634237718 178249464393567522) (.seq (.w4 112241714069282571 125615847053000998 113231643901763022 186553336928994982) (.w4 121248956298891426 55245160388988282 3595083095933570 148556547322744942)))))) (.seq (.seq (.seq (.seq (.w4 51870425485086206 71693787530366 123078715394293770 112241451982062822) (.w4 108446109848505458 250305362065951618 173464243851040674 85928571188614010)) (.seq (.w4 189927063804906642 118295126879573174 121250785960070442 187817199801666938) (.w4 10352045007803614 241159276405263878 273103782747767062 189927063804906642))) (.seq (.seq (.w4 118295126879573174 26634869358267766 205687983164031458 31877730628601182) (.w4 27374946876067974 355625548845050 99291653288564166 148415556541418106)) (.seq (.w4 3591642870517146 188101380700832038 146159745228937122 121386382345572510) (.w4 173323656598593290 118858171344425794 59744891406196306 172619101634237718)))) (.seq (.seq (.seq (.w4 270995923562499362 125609456054769138 216952548705243198 172619101570666562) (.w4 59886878734229074 59181924268443298 96477362946771534 197707869508142766)) (.seq (.w4 191198103595586841 279581942039647730 189927063804905178 118295126879573174) (.w4 279617890924305770 51725079323679389 116886549529957858 51862453915815362))) (.seq (.seq (.w4 108298822332777598 74425445190774 275919009265025034 212873089778124006) (.w4 99012871304714226 187960351145658822 187115793080325338 288164077013372366)) (.seq (.w4 251858267488325298 175716107978738986 189927063804906642 118295126879573174) (.seq (.w4 219765802593918314 94085899513828818 131527268199630502 178109126394579538) (.w4 103654992033286838 138420871220892766 60307858544333770 172619101634237718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97044045300305186 138136724800969719 181770152171077926 131523407097435186) (.w4 97081768123370182 116749728959499381 107878740240042206 253263541178829698)) (.seq (.w4 258747025593533022 210794012070839642 102846490232163177 249459987772675361) (.w4 79872087416965994 176420873481423514 122515146966637438 175857519884702794))) (.seq (.seq (.w4 118858162753966906 72271992426662458 102951463504905894 60168220527101590) (.w4 120826743849944746 121250785960070446 172619101634238782 145457913074228890)) (.seq (.w4 273105066860940850 116744914362472295 249495631725136094 287321700676082657) (.w4 176837304850912130 136023360182716967 117867846414309450 118011989865336114)))) (.seq (.seq (.seq (.w4 251255753410286498 287321700791550494 174168910509182746 18226576337600950) (.w4 253257116738453514 223281526413133178 288300747084470798 258747025593533022)) (.seq (.w4 173042009874045874 121248951903392634 187400300139316570 1376655265432710) (.w4 218776900260010977 273106458505314490 26778097834460506 143060530968592826))) (.seq (.seq (.w4 35119318451821530 49195480974033414 27093313199216842 57491914949197826) (.w4 121529735496932538 40749934808203302 130116246878098638 173464321216286782)) (.seq (.w4 59889155133084486 149820749510280866 121248951953330986 15552309777112994) (.seq (.w4 286897744548922158 118858106919787114 92114500807761490 186553336928994982) (.w4 139685567273439394 21328078788468642 49337245200352866 258043539962004234)))))) (.seq (.seq (.seq (.seq (.w4 213996928173413754 227366847829317102 139687225109583030 85187896663938246) (.w4 143343852832491406 45249406871209438 200769189237162430 71466149414154)) (.seq (.w4 21323183526053234 173042018463975010 59886114215105410 149820749510280866) (.w4 187259313642869546 250554265001725826 95492823351757702 219204215322254522))) (.seq (.seq (.w4 187115002752997314 59887050538424166 149820749510280866 284926745399857962) (.w4 250169163223637354 96477371536968530 214031970753382062 2430636972121353)) (.seq (.w4 48343389572892166 37789770137411558 247633007552041878 145456560094385358) (.seq (.w4 172619896286154814 258751226179162930 139683711966150715 258745934792560746) (.w4 197528803772271258 61298359576364934 210758007404038910 221740608264412350))))) (.seq (.seq (.seq (.w4 70306709928220990 186553336928994982 264941931909681314 210793273408555718) (.w4 297026681774866641 205269992732558126 179372984897181726 7250826195963158)) (.seq (.w4 276201618212978998 145878871419985358 273104723414946618 59744891382729426) (.w4 172619101634237718 121250781609790754 276235393692929402 32165823976636533))) (.seq (.seq (.w4 197107201108936070 198511681415353926 148692813806243630 249318417179810078) (.w4 228351129882140718 173042108667335842 59885775087013170 59181924278011554)) (.seq (.w4 60307858525980730 172619101634237718 178247634737630498 94647861620182394) (.seq (.w4 143623481114265659 102989950812491394 187679138012665309 120548927108650206) (.w4 123921113095540370 49328723840144570 258045932299812874 122837329643247646))))))))
def a21 : List (Nat × Nat) := [(1449,7849822416612606941563865808207891),(1872,1297399851372535627353642205203),(1404,4315539964841481299582346439619591174957031443),(689,76774169017866643368280083),(730,9898392836161969398059191483179112),(1772,745941156411609670543325226760461801078929),(1478,1551060606951045740062762750671670666448081589655791050771),(1520,7849918987421388901348956727034001),(678,91057249757654592611474430720474226812),(14,12756542076190738180725085156801162608332372136274643860480016),(1497,42207167550165299953199475683676758035),(1962,1557204805506299907541863353528534545037660272084402937875),(526,12756621793646189765332209596720531743994861651794673499742227),(1326,13577380161132322955309),(872,34726560428161540093388581806104103742430919174194620462559734094780949117810291696996548654053621779)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122515146971094949 212868300934810342 187957177231939570 173185908468946134) (.w4 94226722824196930 186553336928994982 178106901594443938 276235393692931018)) (.seq (.w4 148516983112539677 276201841619567970 101968057785453942 186553336928994982) (.w4 276236115350196386 187256955770701881 61294026020687986 59886913113366186))) (.seq (.seq (.w4 149820749510280866 276235393745097514 140105649327513933 290555781106046410) (.w4 100138461999341466 146164035850668626 62284767609426078 94088450654541670)) (.seq (.w4 189927063804906102 118295126879573174 7359966644215146 31742769715544066) (.w4 274372099436380974 146301899971435114 237960242827563858 237924620415605645)))) (.seq (.seq (.seq (.w4 173042108532457678 146298090346192466 187114925594574902 6828286331424834) (.w4 264803981747623810 116883903600722526 237923224677457082 173042108766945334)) (.seq (.w4 59744891401215570 264663948823173422 59463407835224086 225533631178410570) (.w4 189927072395102902 118295126879573174 284927299385364514 187114955477294442))) (.seq (.seq (.w4 300235508946243650 118856371846973022 52856007767596626 75505664881528246) (.w4 297309037234423154 258747291881511242 173042108532465270 59886114215103034)) (.seq (.w4 264663948823168674 59463407835224086 225533631178410570 189927072395102902) (.seq (.w4 118295126879573174 174030599642482010 88035768053993506 49475623692508522) (.w4 37507191580852238 258749439323735338 274374234161480026 146298090393242922)))))) (.seq (.seq (.seq (.seq (.w4 187118567584239650 146444458564198306 92683970576719082 59605158904530582) (.w4 60026374971917978 172619101634237718 118720156816182562 226805345279740614)) (.seq (.w4 79870480147126118 36348358801951374 212203630698322 196963611795193858) (.w4 122520043295937798 279718125766677566 286051678901835106 273104723383228078))) (.seq (.seq (.w4 75789343017600814 186553336928994982 264941931909681314 49020204525487850) (.w4 21330794268393474 100140987306679926 38211982642322294 127864455611221290)) (.seq (.w4 118714277028761662 191338450245196042 264940222556473998 189927063804905262) (.w4 118295126879573174 273101317354491186 285208777815072890 353349280793930)))) (.seq (.seq (.seq (.w4 173745993745368302 192607789134027951 204289193952217266 64677210394005374) (.w4 59886114202388646 149820749510280866 62284423983338282 3729647773780766)) (.seq (.w4 15693726929059842 32167670985856582 141939634713461342 213152533287212746) (.w4 146720586345158562 187256955732692534 175851824836580170 72273981093778222))) (.seq (.seq (.w4 121392966501600558 210761091197116538 264945582561494762 189927063804905262) (.w4 118295126879573174 219732119476833586 94969503132617354 56091343050442293)) (.seq (.w4 143065667765600258 180360874677179662 64111743725012130 118858089742144574) (.seq (.w4 59744891380899410 189927046624512586 118295126879573174 145312622972571710) (.w4 143068725988594751 71427649166970214 100136791249067950 247351743035542254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46514906154866594 145315921481110354 59886007015247154 121392966502123170) (.w4 191198103595586878 172619101634237718 265504834573110562 49017395734841798)) (.seq (.w4 47648524121997314 110553555675582438 67768521850292206 183738402514340638) (.w4 146726715221153706 116747310882689110 187253915006078402 226805723184827018))) (.seq (.seq (.w4 273104723449682186 59744891382729874 172619101634237718 97042121272659234) (.w4 137150437175760743 122520670283435866 61297668192671686 178248244679087086)) (.seq (.w4 62279227049710534 213997061365110078 138561608700333926 118859240758513482) (.w4 72271575814839890 60449884482897574 60026374971918002 172619101634237718)))) (.seq (.seq (.seq (.w4 97042121272659234 125608549928179559 11192608666000978 273105298953276922) (.w4 141793846482998239 288302739934871554 110551043065712610 248757966811632694)) (.seq (.w4 47499226709038830 146301058111049330 108582427729007426 121248969078146710) (.w4 253687219277206530 179092162691794590 221734921637268286 227366873730063302))) (.seq (.seq (.w4 96480816184497334 178106901489583790 59886913253346610 291260494101186210) (.w4 142076674219903474 143341275832192282 182047315122390774 206536767666325082)) (.seq (.w4 22588691153096250 188100165167287930 179094031215695046 191619590342380926) (.seq (.w4 250168073415625534 178955617127959802 113231643876592930 59744891382729554) (.w4 92818179659336718 60168220527363742 227366847829706410 221737180820739254)))))) (.seq (.seq (.seq (.seq (.w4 89581805867666163 54254917251337578 15557434575094534 21181084384166790) (.w4 112241916033437562 118858106919783670 143063112300174930 252696894218470151)) (.seq (.w4 47505720816369750 67625194471884386 229198556999517942 182751367614237570) (.w4 118858162753966982 59744891409342034 118713886106913358 98589632184388982))) (.seq (.seq (.w4 172619101634237718 187395691835755810 125609365987067014 31459154788585510) (.w4 28366500261862422 181626094582171382 179514955023060038 197527133206028450)) (.seq (.w4 40743857332749366 118857273670045170 59744891380899410 121250785960070446) (.seq (.w4 99011509670451518 149820749510281970 145494145418466090 15551503226176237) (.w4 258046559365038982 173604985547594190 179231314424599750 197530556085508114))))) (.seq (.seq (.seq (.w4 253683091724376526 258749435113311350 59463408003124530 59887256661854778) (.w4 227365022534928034 118576601856283830 187117257581595078 118008901533866447)) (.seq (.w4 249039360093652318 354577530553722 193445032936670966 191621084990349646) (.w4 149820633483381634 72277034765194026 59605158905054886 221735613128705690))) (.seq (.seq (.w4 187679181119884586 57499061620774110 118015330235286146 179513975673918506) (.w4 67767224778165526 255515904647304986 128148576339559042 187680465278533962)) (.seq (.w4 118857247939040482 59886006826376786 178249464393696930 88034917687954806) (.seq (.w4 210759940149152510 186553337120099014 221735522984595618 180216421930536999) (.w4 258890177019321282 145490065181577254 0 0))))))))
def a22 : List (Nat × Nat) := [(872,1188498910574022880203518501009),(675,990424876846757330541574471820),(455,21468080246560699734770709301594206065237317279756),(1949,2609485309979336948409442376109687063290691603),(2110,23203646897459777342334647210521629919062394249235),(1835,175866787456035475889343472828008184396131549481115667),(1368,2609485309979418078047856982791382852564271123),(674,5131962198562733131951832799379475),(1497,76774169017866642495864851),(978,7379400270197037793299),(1271,7600959364065380802579),(700,4315539957032246532030724845784321588638097427),(1802,1109271655344356004198721257631),(1033,889388645611690553354634410711938053533204503871729452076712521939101073606410259)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 221734921638842405 273104723465147442 59744891410384846 189927072395102902) (.w4 118295126879573174 178109723317575018 126171499882121971 200343668468719186)) (.seq (.w4 103801867060844830 59887093475642614 149820749510280866 48311028132418346) (.w4 22588510787142114 187679181061295722 5279161334830302 17001926582796298))) (.seq (.seq (.w4 28641769001255669 11188851631785158 3875978206970338 352679132464506) (.w4 98170280126912542 215683050855670094 183173579950197634 172901302448231214)) (.seq (.w4 59744891406196306 172619101634237718 121250781609790754 187819905662782842) (.w4 126282444269880930 186554037202911550 126707113575124258 126355414677258558)))) (.seq (.seq (.seq (.w4 121253534661285081 11192630100595658 137715487176855054 94368928100228690) (.w4 40040027099860898 143482103491658542 130540649731915838 214698034267098622)) (.seq (.w4 93101011991338150 173464239525793178 97469045233750906 189927063804906098) (.w4 118295126879573174 289253719868642246 98173217952041594 121389784075144498))) (.seq (.seq (.w4 22595322584926951 290557086752902426 122518535815501582 100137705821637242) (.w4 131101499644250706 98168948763598250 145598672089322710 118858089742142078)) (.seq (.w4 94226619734498898 186553336928994982 178247639082799266 94368700466957686) (.seq (.w4 124767732736393534 190209599711678306 59744891372904018 172619101634237718) (.w4 210757350438800674 67768065332316914 215687839590583070 97466073088597454)))))) (.seq (.seq (.seq (.seq (.w4 186553336928994982 178106901594443938 145912612674932086 250304678972295881) (.w4 175716344198273010 189927063804906194 118295126879573174 220015518436758470)) (.seq (.w4 71805425485278 48344192731644658 65095475694473134 122654840887251074) (.w4 128569891218328822 185707670938130294 11618481586902166 145880134194239886))) (.seq (.seq (.w4 175716030660938494 113225454972374322 186553336928994982 118715681508495522) (.w4 118575038461580234 26673437044281395 69597554994648422 273104723415077698)) (.seq (.w4 118714276981049294 140071857655450998 118010293103297114 94086608167574402) (.seq (.w4 44402688339017878 258046576618574966 122520786426596042 92960167019480966) (.w4 267196617955808470 175715304865598990 59744891403176658 172619101634237718))))) (.seq (.seq (.seq (.w4 188134537839316258 145880903026810901 59887256771566538 149820749510280866) (.w4 121250785904366378 250308118217330042 94508927968808802 118295552107809522)) (.seq (.w4 98628226768903530 251572029349760089 59744891419172526 172619101634237718) (.w4 18058017232456994 143065732380558910 86765307966457178 107179270426922874))) (.seq (.seq (.w4 71004234238594462 95775582647950194 118858081082477378 96055541363182138) (.w4 97042185506064038 92822994508913110 59323679633114782 60168220682028690)) (.seq (.w4 149820749510280874 116886948807775018 1906877679342958 127864442759615534) (.seq (.w4 273107527984021806 101017341028013254 254245195550629657 100984656390588678) (.w4 193025899950048302 232716057854284998 62988360533741634 92677459351374506))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59605158904530582 149820749510280858 118720156813824810 226805345365985990) (.w4 125716693954142330 273105298789438282 57218959939444858 146301066713829430)) (.seq (.w4 221317011683119138 146860258494317246 125753423479902146 206536728941760598) (.w4 71427009170310982 97886361441994742 180217027627258986 206118154331690282))) (.seq (.seq (.w4 99716077680662630 96059170609632622 173042031348883578 101967765868973362) (.w4 92677459351373830 59604338565777046 60026374971917978 172619101634237718)) (.seq (.w4 97042121272659234 226804009644922726 123500540219198194 67204721428565083) (.w4 111261039820081010 258888673572228658 193590233018337014 190074042008147322)))) (.seq (.seq (.seq (.w4 264661281522909234 146444458564195526 172619101570667702 113225454972374322) (.w4 59887200856770266 92677695575623330 59605158904530582 60026374971917978)) (.seq (.w4 88036846126566702 117873445834037550 88033161012647590 210757397647919786) (.w4 59744891372899014 172619101634237718 124309349290282274 273105127100449086))) (.seq (.seq (.w4 125749231582088875 194534680222568118 218217527031729402 208365920121097898) (.w4 28925584887057658 191757939842288946 253263927602419022 37789465228417918)) (.seq (.w4 147145521753425030 173042009874046094 223459638826046330 130678711508867401) (.seq (.w4 97148057590238842 222156726037714066 128427263911987086 273104723417042930) (.w4 59744891406190986 180216159927994238 96479158365393854 177687961789597358)))))) (.seq (.seq (.seq (.seq (.w4 47500656859322539 89160980677167075 141515940485597518 36382807726558798) (.w4 28640978882856234 49328723762416994 176275059227558930 173042108669035558)) (.seq (.w4 59744891401211186 10912466240081258 223420821000487118 85188145620782362) (.w4 86766738455989570 49051389116090854 57498842646386202 189508806992266302))) (.seq (.seq (.w4 147851214907707266 175575297546457990 194682710312817490 85220893669786514) (.w4 89159803845805402 148975014569643914 227787406707167219 144049099344644582)) (.seq (.w4 46515906832437174 120542532829646834 20338072460526122 176279238271762442) (.seq (.w4 248337016986736810 175855496767144142 92121020623295286 120824957022439818) (.w4 180217719058535726 96479158365393854 177687961789597358 122515585151472466))))) (.seq (.seq (.seq (.w4 71560782715795 253265951709004998 10907376573160486 135601813467629154) (.w4 129412331886939962 122096589640109926 120969693323924346 80826082341490074)) (.seq (.w4 298014429945858374 89159846783814010 352404399525870 123921104442429558) (.w4 1901375791633298 147989736230163282 147286254893863038 110275400705052502))) (.seq (.seq (.w4 92117966952534918 81138273846102410 180220210204577130 60168220649788350) (.w4 177968152629282474 60449884605192458 64252618684434098 119843823406484766)) (.seq (.w4 273104723427395794 189927063804905262 118295552107288674 186872285600485538) (.seq (.w4 123921113086103673 147004848645544266 186833244326400102 273104723531470250) (.w4 190775517537568558 191056571599359386 298611606367701862 0))))))))
def a23 : List (Nat × Nat) := [(1033,8855139796094808760339),(1906,4746648410480293625386665704521747),(897,9371648630159615729683),(1034,4198966403824271140053254283001875),(1778,626468691908180152073449611283),(1336,343039023789086099600962045470289143635987),(717,7527172387770542596115),(790,152938488257776598134767802),(689,9371846803938798960659),(938,711654512695975955),(66,7526983236586192863251),(830,9736183075422838206032837109612640),(1550,1008893188419747859),(916,11115302741293965979385579864817683),(1587,628946082922218609922392875022),(932,345766765810154254992909246636945884545043),(504,7464520983750235921911766147784752),(2121,227107150096827553758669179554424343130587365057378018736670212115)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 180221056413535825 60168220649788350 97043920827254442 189927063804910954) (.w4 118295126879573174 125749287416668455 91134796337487442 273104723363563962)) (.seq (.w4 19318895030503230 205269309821485450 112243681197230062 3027327146330554) (.w4 265082716556041274 116744901344173878 172619101634235814 59181924436479282))) (.seq (.seq (.w4 72271992421551250 192042154809427622 177827316345277742 60168220582155570) (.w4 130398705567467178 48597708614997294 46514429297231174 20338072700260390)) (.seq (.w4 176277576119418890 124206552257331530 273106376979582586 186834326632863022) (.w4 180921461264192442 254244310742403338 194853657803163982 125330549541898126)))) (.seq (.seq (.seq (.w4 238201877707555654 176275059227558106 10910997311329486 175855282019041334) (.w4 173042035641357494 273104723414159522 72270622373775754 59322910834230950)) (.seq (.w4 191901387379639954 186834326629322138 190915829813021758 60026374971919650) (.w4 129376727718500618 29528022682763582 124204696807083661 124244352347341638))) (.seq (.seq (.w4 247909959846793197 121813830405390890 254247918620576886 107320914250500538) (.w4 172899756207180666 62983481395316374 128989531061423098 126030745211702334)) (.seq (.w4 44402688320671358 190774160323449746 191056571599359386 175853332149767014) (.seq (.w4 116886957449614134 96481374556328962 191902448113485486 59744891410388298) (.w4 172619101634237718 177689413543333154 109426702395544371 209632270762051934)))))) (.seq (.seq (.seq (.seq (.w4 46514429287925094 353349267951726 10631059936838894 148554137870074926) (.w4 147286254889668222 173042108603371350 65234937810849074 59181924284172158)) (.seq (.w4 192042159226426698 128995019966451098 190915829813024866 59885633154779830) (.w4 225537256246412962 60449884605191098 189933325901825714 118295126879573174))) (.seq (.seq (.w4 121814758145035903 149394263396910406 250164461250483826 1760367603294490) (.w4 147708480240160890 124204817184788638 175858194116583718 101972644808168246)) (.seq (.w4 191762913215710886 177827316421301550 60026374971921714 177687961899439198) (.w4 60449884517635382 149820749510280882 139512738812597034 118008480875874482)))) (.seq (.seq (.seq (.w4 186555389991131342 184439443368940474 65662054938119178 175714810817613378) (.w4 59322910869364306 113231729830987410 88034664128775846 190915829813021422)) (.seq (.w4 60026374971919650 127547269218900234 65655745618969342 42997396494681518) (.w4 121109936727201222 119846267173798934 45108532012326202 37085653224982086))) (.seq (.seq (.w4 44404024048680962 175857210493178770 273106458581341366 118295285821672146) (.w4 225533656949000886 100557818159764410 190777695020717362 174023727620754226)) (.seq (.w4 97147748283909182 108440238551795614 132645390111280698 59886775814394754) (.seq (.w4 59181924244981410 88034664250807234 190915829813021422 60026374971919650) (.w4 97145613797103882 262688615912772730 133489814915188554 67486600185582466))))))) (.seq (.seq (.seq (.seq (.seq (.w4 110273253167662742 177827316334266822 60026374971919650 190913471873620234) (.w4 100844232479804814 296432268020352678 42998856783568170 175008486361074698)) (.seq (.w4 128846925196234142 176275059227559122 128424124255507662 263111803512492882) (.w4 273106376979579702 59181924244982578 122093510094951362 59744891420876450))) (.seq (.seq (.w4 180217358250609726 96479158365393854 177687961789597358 119418479810612011) (.w4 176563947504603110 47499553238094754 139546938488456802 257201967026868298)) (.seq (.w4 175434560057971590 5668892013171642 31736907080991142 119838884031436598) (.w4 118017461652495206 119984036892836886 118430779164525766 18366433369063778)))) (.seq (.seq (.seq (.w4 43418135808508270 351863048307742 176275059268846822 40744643471148378) (.w4 147427065405445326 173182768847197062 65234800203338550 120824939842045822)) (.seq (.w4 122093376952014126 137857680636054830 70301994008251670 273104723435129582) (.w4 67770965481166154 275919211109485354 190915829813021842 60026374971919650))) (.seq (.seq (.w4 85923975575443722 42964665672730278 12456390858969954 43417633281220238) (.w4 176275059227558942 187393209182394698 273104723414553478 57492430238846350)) (.seq (.w4 41736316833661039 282115603328992134 20056717787989006 70375220117610) (.seq (.w4 21327740338242934 189508807125570834 57491382302609282 175575297546457990) (.w4 38215539069883266 118430975611995434 359774389998886 123921138802167962)))))) (.seq (.seq (.seq (.seq (.w4 140250626107184018 175856038052958314 59322842220270394 120969693182101138) (.w4 174024032618220830 118573457910468430 118858763979917262 192179014065266258)) (.seq (.w4 110270508722096006 177827316348034722 60168220582155570 122517406219568810) (.w4 69772433121544586 71005664316956205 43000630762478798 49328882669650090))) (.seq (.seq (.w4 44402688348062930 187393209172956050 137997327265498722 137857680636055398) (.w4 67771055680064790 88034303389535534 186552907633593406 64677210394006326)) (.seq (.w4 59887256676403150 191760692774504098 190915829813024046 60026374971919650) (.w4 118575072873879818 142605330017619230 120683382205253954 69040033877531330)))) (.seq (.seq (.seq (.w4 128708708802037938 28925623347910322 118858102624687286 59744891401215570) (.w4 37369408893816170 147005617491873894 3874821848273850 298435155320737894)) (.seq (.w4 243977556536921538 5982814505863390 67771055626850190 43417908211420462) (.w4 44402688321717278 40744643354760082 149678826570978510 175855217677766498))) (.seq (.seq (.w4 273104723417043766 59744891415889710 190775517537570154 118295685251404802) (.w4 225533656949000886 118152740098347962 273526905687543183 39761963513348918)) (.seq (.w4 36662508743754074 176275059227558138 187393110515975466 147286254910640238) (.seq (.w4 211607234117308246 175716108049519494 113225931713744178 190775087974386514) (.w4 12212582850301338 32335423897538517 0 0))))))))
def a24 : List (Nat × Nat) := [(1327,7526974222786714238995),(622,10953127644387424161475829389533203),(209,6346382602069302673427),(1560,9371720697651271794707),(979,22197388938890957268406602234864663355769269318263233239474188),(27,179608139445053131314722031858891553745080566245646352),(867,526799311749342879611221044188732770230291),(86,50059263617628444176326500917980701045507771596819),(229,40011417550698402774034619729722757026534650011667)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 203303649310606229 39762517426373642 40462704489988438 227783893372698990) (.w4 353263242512438 44406274749831298 133352552044629250 194572569260131126)) (.seq (.w4 148413400381726550 138560625121103954 175855097438732634 149820418784301878) (.w4 101972644808168234 82968080188245670 59604338566825654 190775517471114906))) (.seq (.seq (.w4 177827316421301558 60168220582155570 122517406219568810 10348041935097130) (.w4 82651928918036150 80715520192874546 262690325323517414 236517382969169738)) (.seq (.w4 47499875245559262 10068968900724322 173603486607412714 59181924244987474) (.w4 190777694984276226 353568196199462 44121204788888814 183455055014728594)))) (.seq (.seq (.seq (.w4 102673828383364034 186553336929519286 175855101780758690 177684916763956022) (.w4 22589786433816135 37374137552015042 67911784629968183 124343295581687134)) (.seq (.w4 44402688359472438 175857210483741586 59744891395445558 96481374556328962) (.w4 183455054896105134 102673828383364034 186553336929519286 174025514432139426))) (.seq (.seq (.w4 125858294804581878 125933202213503270 273105109810089433 133489823503125979) (.w4 273104938117959118 190034589506805098 88035092673170710 59887256853351486)) (.seq (.w4 190915829813020322 65937345154058934 225537256246417506 60449884605191098) (.seq (.w4 189933325901825714 118295126879573174 126593686579879587 219622863025020578) (.w4 177687961899439198 60307858544334134 186553337120099014 275954640373485730)))))) (.seq (.seq (.seq (.seq (.w4 118574020533094329 31457433679069479 50455143581158758 204986619481493654) (.w4 62700546136281046 69596824906699798 273104723415077694 59744891395442638)) (.seq (.w4 81136968125844522 189927080985299998 118295126879573174 149676387003206954) (.w4 281833916922957746 298863347401430138 70301109253245874 59887093478394022))) (.seq (.seq (.w4 59322910839342754 190915829813020306 60026374971919650 194677122724075786) (.w4 3027327055495610 69315202678358618 238904671941101418 118855203458457902)) (.seq (.w4 59744891415895634 192178846438197118 46515905711805774 140106564240605826) (.seq (.w4 141373450739319386 229473095432078006 44551431621246990 11616222355719406) (.w4 126599089559376722 138560625121103954 175859912046477606 70306709928219446))))) (.seq (.seq (.seq (.w4 59181924283254654 180220214500594990 60168220649788350 65941313761904298) (.w4 225537256246417506 60307858544334134 61716350189247850 149820852468254374)) (.seq (.w4 192077180322255658 205689194342056185 2893246774973330 148552471435219794) (.w4 175855986519772670 122517264437154622 22589786436570623 123922938353750150))) (.seq (.seq (.w4 138560564990905870 118859266580613858 190775517524074066 10314878394111310) (.w4 191900094532880262 219622862947685714 225537324965891482 177827247700776246)) (.seq (.w4 118855770461508914 61716010786823762 102669821024602962 60168220528150198) (.seq (.w4 149820749510280874 85963506399122218 9644488823869049 178106991828868342) (.w4 215723719770838198 273110023252025341 86768305921231559 93245735106972530))))))) (.seq (.seq (.seq (.seq (.seq (.w4 258608298297202774 75790287943305926 186553336928994982 182751238710169762) (.w4 264941841668707414 232680956073675826 149820749510281866 75618318531236650)) (.seq (.w4 105767368643382594 224271877192620546 219627952547761026 103234403117239346) (.w4 189927063804905578 118295126879573174 183175418189520234 249883938640334234))) (.seq (.seq (.w4 9648079362138434 93105736467808518 131101039972649918 183172991659481390) (.w4 94225670706107466 186553336928994982 264941931909681314 130783462566464958)) (.seq (.w4 133110814120018194 9644488823869049 121249407307947254 118295552032183242) (.w4 110131449511517778 19495820803382426 193450852600715518 183458864647312490)))) (.seq (.seq (.seq (.w4 273104723414553478 59744891410386066 264658687301978982 189927072395102902) (.w4 118295126879573174 247390247247877318 205655046155213253 139400579098411906)) (.seq (.w4 113513320739309746 206118489273207866 180222495046571022 37514089230046266) (.w4 187118692051784530 94935736056356026 181769387819079022 173464243859037538))) (.seq (.seq (.w4 101966687832182066 59744891413006442 96477354356574794 186553336929257134) (.w4 299563354045092002 85924014160809334 99439244558310762 193872657171548939)) (.seq (.w4 114777020441892226 60449884482897574 149820749510280882 258925571735622442) (.seq (.w4 178250950430234645 59323679856729278 59463407835219602 172619101634237718) (.w4 121247968542395682 99580050766138230 225538763747954802 101967460784873794)))))) (.seq (.seq (.seq (.seq (.w4 186553336928994982 264941931909681314 105772749179029898 114780185812994854) (.w4 60449884482897574 59463407835219634 189927072395102902 118295126879573174)) (.seq (.w4 183175418193055166 226801690417995747 94232512470784158 186553336928994982) (.w4 94262542906757282 178251972724462685 189927080985299814 118295126879573174))) (.seq (.seq (.w4 292383538869607655 143060530953525874 110132395366876198 187119675685802018) (.w4 260439191380366542 173042035641357190 189927055214709326 118295126879573174)) (.seq (.w4 7251500459560382 181348243620077138 212871758540905166 118858643807340266) (.seq (.w4 59886006866353746 60307858544330402 189927072395102902 118295126879573174) (.w4 294918878323248334 193025912810964302 173183189801439098 72276648243830690))))) (.seq (.seq (.seq (.w4 106475853652107386 92818196839730366 186553336928732830 123782231089287330) (.w4 115337522153458166 227329478529190282 114774941578630746 186553336928994982)) (.seq (.w4 123782231089287330 264940944002583030 226803902258908115 94226997735528606) (.w4 264941931922656118 99012247316826506 115337724176305026 59744891420871110))) (.seq (.seq (.w4 31596040754203699 27375071559227870 98305146484102598 258472551401330350) (.w4 258045073351706318 221738834367812426 122515335964332090 173464321129780310)) (.seq (.w4 273104723417043782 59744891406190382 172619101634237718 85924014311410978) (.seq (.w4 193873583660436342 99014421612664194 173464389845059278 68470933675380018) (.w4 102669821024603326 60168220528150198 2090752214698 0))))))))
def a25 : List (Nat × Nat) := [(893,7526983229985968979987),(401,1557195077203204895520796624546242653717672696602754703376),(1869,61149355975638445942453980462057676817),(894,7600770206280807202835),(886,6346391609268557414419),(1350,14610740135269613281418),(73,1020139065009787158796512215180),(150,91278585209716034226200593),(557,35352758412636462948189481348249434274201931546643),(895,40376815245809054236437697998260737074765083967507),(610,1144008874224746515),(1532,4908882927905660350944331376107539),(689,7527172388870859530259),(1653,5132031523204933113247227150336019),(945,1094461581339402259),(861,70729539874755302063349779),(556,129968048873633883526348945),(706,1262775918427248830669345480830),(1839,42374051288193132390902161076017430547),(2040,631425893264505106176561897491),(669,5172596341203052240450222828781587),(1849,5192928284428350541182691104276499),(513,347130056003646473288244820982644761133075),(733,60452637390361726093852691),(780,958242668762995722555390926972),(692,581892271101519092028193865747),(486,105325098507163970158575153814482640870751557283809435132063088659)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 172619101634234265 68507591082183970 32020576849694653 263818699135847782) (.w4 173318472469513254 120831468247782210 263847703092991174 37510262471726917)) (.seq (.w4 270991453359374942 263813201638399162 145320431190868058 216951307459695814) (.seq (.w4 68474335303507322 59181924268444498 96477362946771534 265785721079793326) (.w4 59886612447431110 149820749510280866 85923756476797738 92719154948808042)))) (.seq (.seq (.w4 92681303531788553 59887256678370510 149820749510280866 85928322027033386) (.w4 178250524152662902 92680186806343982 97499505151904466 70375421320085)) (.seq (.w4 209628963544827254 46514884554723298 275638139880280914 187119675691311270) (.seq (.w4 260440273583152314 173042108561824998 123780435687705166 119847139030011166) (.w4 118855959356574250 59886612463820370 149820749510280866 89723668662391594))))) (.seq (.seq (.seq (.w4 91593005903186642 91555403624945929 59887256678370510 149820749510280866) (.w4 85928322027033386 178250524162493302 103235498432993582 118295552032574070)) (.seq (.w4 48733330761653610 3168051793697822 139548776707064882 172619896152854602) (.seq (.w4 187400300292543286 235250140173210491 127445812487982514 175575383407526174) (.w4 59886612605635890 59324164971890338 177967980831770258 494134005405962)))) (.seq (.seq (.w4 83108807998801138 259593095668370862 3172870695099774 118858102624682222) (.seq (.w4 114774499183631954 109143728308554766 184158433159613802 59887256688069750) (.w4 180217731912763042 115336203566779062 60307858544333918 172619101634237718))) (.seq (.w4 259879886609026338 92119637587463882 115337058313899434 353349141728402) (.seq (.w4 71745302627566 175856802591212774 131523239639192374 352112197831474) (.w4 175434590126146798 118154402300368078 107883297199951214 122656150728022794)))))) (.seq (.seq (.seq (.seq (.w4 110693489984343158 96481374556328962 191056738988132014 60449884593002762) (.w4 272968654506100402 28927994242473346 115337182820766650 273104723500140938)) (.seq (.w4 59886775618704686 172619101637379746 266029307046595874 242421824898007046) (.seq (.w4 38216711587830098 266209458364416286 175851760374976186 67488983799239470) (.w4 120965677330402318 112382176788680090 180217731936226030 60168220649788350)))) (.seq (.seq (.w4 225537655678371498 60307858544333762 265791077101276494 177681961860925894) (.seq (.w4 85923756452415194 190777999960382826 59744891406190334 118295126879573270) (.w4 209630285380031670 44402688359466638 187393110398407570 147989736124519250))) (.seq (.w4 119841401002463322 112246477166681646 118574020533099906 175852374425540462) (.seq (.w4 92121020623295286 120825055808392338 122515361782762942 177968384614276390) (.w4 107877125274143590 101971743001087182 177827316298221222 60026374971921714))))) (.seq (.seq (.seq (.w4 172619101634237718 97466133292322082 83108808057784714 91698335702915818) (.w4 59744891420871226 109143728308554766 115338058992780982 10911060661341614)) (.seq (.w4 127406587653983862 129592376907858230 10907376556510753 15560414190870098) (.seq (.w4 7670414426705514 175856871187873802 128106534086972214 7675911985758518) (.w4 7713711992802914 174027623114809461 147285997204475886 87609319639715910)))) (.seq (.seq (.w4 120544306760190406 114076262141070766 89726104033762982 118856328868596730) (.seq (.w4 64670681988275794 59744891422313298 192180646089530730 180217732008449354) (.w4 60168220649788350 183455054920222378 177967976631571766 60307858544331474))) (.seq (.w4 172619101634237718 44967101887253794 263674255099101814 149399795337072526) (.seq (.w4 115900098464649350 49336824163274178 174027283839254538 187432869027320710) (.w4 32020576849694677 911 0 0)))))))
def a26 : List (Nat × Nat) := [(692,7379472337689902022675),(1246,2676367123148996059236858104868358438208798739),(875,2372493934026948445107633045086779839765987384003355181216),(925,7526974227184760750099),(920,6420169582762187407379),(54,18819108509844620382480152665646954675554002370579),(1041,2497963888804859496702650367652850420131790867),(840,9334827209503114493971),(1331,2746424342758611885293254128138591485796002907925676138515),(227,335256786400767106787679540558044876503407145154502675)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb1920322063f0c72188430105f50ba016fc2d6c5478a8e14e829cc5390a6c14c829744f0891a1156209c3f987c50f76188430005780a7c14f429e053b0a58149c23d044d087410281b30365039004e0097012a0214018c0258018 else 0x287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb) else (if page < 3 then 0x28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b else (if page < 4 then 0x297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b else 0x29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb))) else (if page < 8 then (if page < 6 then 0x2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb else (if page < 7 then 0x2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b else 0x2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b)) else (if page < 9 then 0x2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf2b7c56f4ade15bb else (if page < 10 then 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff2bfc57f4afe15fb else 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c else 0x2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc) else (if page < 14 then 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc else (if page < 15 then 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c else 0x2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c))) else (if page < 19 then (if page < 17 then 0x2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc else (if page < 18 then 0x307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc else 0x30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c)) else (if page < 20 then 0x317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d else (if page < 21 then 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd else 0x327a64f0c9d993a327264e0c9b9936326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c819902320063fcc7f18fd))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x32fa65f0cbd997a32f265e0cbb997632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e else 0x337a66f0cdd99ba337266e0cdb99b6336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e) else (if page < 25 then 0x33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be else (if page < 26 then 0x347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe else 0x34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e))) else (if page < 30 then (if page < 28 then 0x357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f else (if page < 29 then 0x35fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af035de6bb8d769aec35d66ba8d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf else 0x36806cfcd9f1b3d36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b08360e6c18d829b0436066c08d809b00)) else (if page < 31 then 0x37026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36906d1cda31b4536886d0cda11b41 else (if page < 32 then 0x37826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b82 else 0x38027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc2)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270d8e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c02 else (if page < 35 then 0x391e7238e469c8c39167228e441c87390c7214e421c8339047204e401c7f38fa71f0e3d9c7a38f271e0e3b9c7638ea71d0e399c7238e271c0e379c6e38da71b0e351c6938d0719ce331c6538c8718ce311c6138c0717ce2e1c5b38b27160e2b1c5538a87148e289c50389e7134e261c4b38947124e241c46 else 0x39a8734ce691cd139a07338e669ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca23940727ce4f1c9c39367268e4c9c98392e7258e4a9c9439267248e489c90)) else (if page < 37 then 0x3a427480e8f9d1d3a38746ce8d1d193a30745ce8b1d153a28744ce879d0d3a18742ce851d093a10741ce821d033a047404e801cff39fc73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf139e073bce771ced39d873ace751ce939d0739ce731ce439c67388e709cdf39bc7374e6d9cda39b27360e6b9cd5 else (if page < 38 then 0x3ade75b8eb69d6c3ad675a8eb49d683ace7598eb29d643ac47584eb01d5f3abc7574eae1d5a3ab27560eab9d563aaa7550ea91d513aa07538ea69d4c3a967528ea49d483a8e7518ea29d433a847504e9f1d3d3a7874e4e9c1d373a6c74d4e999d323a6274c0e979d2e3a5874a8e941d273a4a7490e919d22 else 0x3b98772cee41dc73b8c7714ee21dc33b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6276bced69dac3b5476a4ed41da73b4c7690ed11da13b40767cecf1d9d3b34765ceca9d943b247644ec81d8e3b18762cec39d863b047600ebf9d7e3af075dcebb1d743ae675c8eb89d70))) else (if page < 42 then (if page < 40 then 0x3c5478a4f141e273c487888f109e203c3e7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f061e0a3c127820f039e053c087808f001dff3bfc77f4efe1dfb3bf477e4efc1df33be277c0ef79dee3bd877acef49de83bca778cef11de13bc0777ceef1ddd3bb87768eeb9dd63ba8774cee89dcf else (if page < 41 then 0x3cfa79e8f3c9e783cee79d8f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd2799cf331e653cc67984f301e5f3cbc7974f2e1e593cb0795cf2b1e543ca67948f289e503c9e7938f269e4c3c967924f241e473c8c7914f219e423c8278fcf1e1e3b3c7478d8f1a9e343c6678c8f181e2f3c5c78b4f161e2b else 0x45be9d8135ba1d1446088152c926fd43f088650ab25994ac09a450a0a7754f0a7c20f829ebd3d787aecf5c9eb73d6c7ad4f599eb13d5e7ab8f559ea83d4e7a94f519ea23d427a80f4f1e9d3d387a6cf4d1e993d2e7a58f4a9e943d267a48f489e903d1e7a38f469e8b3d147a24f439e843d067a04f401e7e)) else (if page < 43 then 0x485e9a792b325304db48b15139218f47d87fa5317a04f40688894ff826ba4af68ff12baa5444d767f3d0d3239c41ea937912aa46a41c0874d20fa73b42c892dcf9fa16d41a49cc931da59c4e4486e912fa6c2495494912b4a14e4a1896e9199a74a4d7e9af9249a6b9484893a136f9f8b45c88b65392a2de else (if page < 44 then 0x3e628725289a60f43fa927d339a4cc4398933d185a64749d69551299256e4a7891f93a09f6243a48a212a5255c492e99f509a209844709bb10d420dc48529d7d3701fad4c5c8aa52a9a1c44e269d6d3a3a758495c9a6d279a5684146871d36420d14da69b05265a4954ea69a512faa48c4032834d2f6a42e else 0x400c9159135a3343eb28aed160228e4802875d117a65c4e3699490f2a14f45008b512cc21d44a3e861515121503f727db1234a299454299c105a22a03e7c8bd8ffa245242368b1d2ab22b74a628984fb2a2cd447287c122da615465a8a9134aa32c4c5a906917aa1c548f699393b0a6c041d48719145a451))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7971 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-7971)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2880) : wantedMask i=outRhs i := by
  by_cases he0_22 : i<1408
  · by_cases he0_11 : i<704
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := outPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := outPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_8 : i<512
        · by_cases he5_6 : i<384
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
        · by_cases he8_9 : i<576
          · have h := outPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · by_cases he9_10 : i<640
            · have h := outPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
            · have h := outPg10 ⟨i-640,by omega⟩
              rw [show 640+(i-640)=i by omega] at h
              exact h
    · by_cases he11_16 : i<1024
      · by_cases he11_13 : i<832
        · by_cases he11_12 : i<768
          · have h := outPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := outPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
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
      · by_cases he16_19 : i<1216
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
  · by_cases he22_33 : i<2112
    · by_cases he22_27 : i<1728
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
          · by_cases he25_26 : i<1664
            · have h := outPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := outPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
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
    · by_cases he33_39 : i<2496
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
        · by_cases he42_43 : i<2752
          · have h := outPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := outPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := outPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2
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
