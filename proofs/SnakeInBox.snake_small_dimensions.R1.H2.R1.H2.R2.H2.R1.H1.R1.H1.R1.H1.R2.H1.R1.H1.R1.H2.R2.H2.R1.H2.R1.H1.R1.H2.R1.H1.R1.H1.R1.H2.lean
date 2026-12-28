import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
def prevDec (w : Nat) : Nat := (List.range 38).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4901090420104040810103f80e803740db03680d8035c0d403380c803140c402c80af02b80a702940a2028409f026809502500930248091024008a021c08601bc06d01b00670190060016c05a015c055015004f013404c0120045010c04200fc03e00f003b006c01a00640180058014 else 0x87021b0860215084420e081c20007f41fa07e01f707d01f107b41ec07ac1ea079c1e507901e307881e007681c9071c1c607081c106fc1be06d019a066419706581940648191063818d063018b0620184060417205b816c059816105781570530145051014104ec13004b812d04b0126) else (if page < 3 then 0xc083010c002fe0bf42fc0bec2fa0be42f60bc82f00bb02ea0b9c2cd0b302cb0b282c90b202c70b182c50b102b20ac42b00abc2ae0ab42a60a942a40a8c2a10a8029f0a742980a5c2950a5029309c026f09b826a09a42680990263098825e093424208e423808d423408ac229089821f else 0x11c845b11644581150453113c44c1128445110c442110043e10f443c10e443610c842f10b042b103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f40fc43f00f7c3de0f683d80f583d00f2c3c80f1c3c40f083c10f003b80ec83b10ea83a90e283890e203870e1833d0cdc304)) else (if page < 6 then (if page < 5 then 0x1528546150454014fc53e14f453c14ec53a14e453814dc523148851f146450d143050a1424507141850513b44ec13ac4ea13a44e813984e413844e013504c212fc4be12f44bc12e44b612d44b412cc4b212c04ac12ac4961250490123c4891220485121048311f447b11e847911e0473 else 0x183460c182860017f45fa17e45f517d05f217c45ee17b45ec17a85e917785dd17645d8175c5d117385ca17205c217045bb16d85b516d05b316c85b116ac5aa16a45a816945a0167c59c1668599165c59416445901638585160458015fc57815dc57515cc56d15b056b15a8552153854d) else (if page < 7 then 0x1ad86b51acc6b21ac46af1aac6aa1aa06a41a686991a586951a506931a446901a246861a106831a0867c19dc67419c866e198465b1960657195865519506531948651193464c192c64a1924648191864118fc63d18dc63218c463018bc62e18b462a18a4628189c626189461f1860616 else (if page < 8 then 0x1de47771dd87741d907631d887611d8075f1d7475a1d607561d547431ce07351cd07331cc87291c987231c887201c7471a1c587151c507131c487111c2c70a1c247081c1c6ff1bf86f11bc06ef1bb86ed1ba46e81b9c6e61b946e41b586cc1b2c6ca1b206c51b0c6c11af86bb1ae46b7 else 0x2184860217c852214084f2120847211884520d883520d082b201c7fd1ff07fb1fe87f91fe07f71fd87f51f987e51f887e11f807dc1f6c7da1f647d21f447d01f3c7ce1f1c7c51f107c31ef87bd1ef07ba1ed87b31ec87b11eb07a61e5c7921e4478d1e2c7871e187821e0077f1df877c)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x25589552550951254094d250494024f893d24f093824bc92e24b492c24ac92a24748fb23e88f823c48ef23b88e523908e323808df236c8d723588d523388cd23308cb22f48bb22e48ac22ac8aa22a48a82264894223c88c22248882214884220c882220487421cc87221c487021bc862 else 0x2828a092820a0728189ff27b49ec27ac9e927a09e327889e127809df27789dd27709db275c9d527509d0273c9bd26e49b026b89aa26a49a5268099f267899d267099b2668998265c996265498a260c97c25e897925c096f25b896d25b096b25a89662594963257495c256c95a2564957) else (if page < 12 then 0x2a18a852a10a8029fca7e29f4a7629d4a7429cca7229c4a7029bca6e29b4a6c29aca6a29a4a68299ca662994a64298ca622984a60297ca5e2970a5b2968a532944a4c2928a4928fca3928d8a3528cca3228c4a3028bca2e28b0a2b28a4a28289ca222878a1d2844a10283ca0e2834a0c else 0x2c2cb0a2c1cb052c10aff2bf8af82bdcaf52bccaf22bc0aee2bb4aec2ba4ae42b8cae22b84adc2b68ad82b58ad52b50ad22b40ace2b34ac92b1cac52b10ac12b00abd2af0ab92adcab52accab12abcaab2aa4aa32a84a9f2a74a992a5ca932a44a8f2a38a8d2a30a8b2a28a892a20a87)) else (if page < 15 then (if page < 14 then 0x3090c11303cc073014bfb2fe4bed2f9cbe52f84bdf2f54bd32f1cbc52ec4baf2e84b9f2e74b9b2e5cb952e3cb8b2e1cb852e0cb812dfcb7b2de4b752dccb6d2dacb692d9cb652d8cb602d78b572d4cb512d04b3f2ce8b382cd8b352cc4b302cbcb2d2cb0b2a2ca4b282c8cb102c3cb0d else 0x3488d21347cd1d346cd1a3464d173458d153450d123414d043400cfe33f4cfc33dcce63394ce2337ccdb3368cd83358cd53340cce3330cc23304cc032fccba32d4cb332bccad32b0ca9329cca53290ca1327cc973244c8d3204c7f31f4c7b31e4c7531ccc7131a4c4530fcc3d30e4c37) else (if page < 16 then 0x36b4dac36a8da936a0da73694da33688da03678d9d3664d973650d933648d913630d8b3628d883618d84360cd8235f4d7c35e8d7935e0d7435ccd7235c0d6f35b4d6c35acd663558d54354cd51353cd4e3524d483518d443504d4034fcd3e34f0d3a34e4d3734d4d2e34acd2a34a0d23 else (if page < 17 then 0x395ce523940e4e3910e433908e4138f0e3938dce3538b4e2c38ace2a3894e233884e1f3878e1d386ce183858e133848e113840e0b3824e073814e033804df737d8df537d0def37a8de83790de33784de0377cddc376cdd8375cdd53750dd33738dbf36f8dbd36f0dba36e0db736ccdb2 else 0x3cfcf3d3cf0f3b3cd8f263c94f243c88f1f3c74f1b3c68f163c54f113c20f073c0cf013c00efa3bacee93ba0ee43b70edb3b64ed73b58ed43b40ecb3b14ec13ad8eb53ad0eb33ac8eb13ab4eaa3aa4ea83a9cea63a94e9e3a74e7a39e0e7339c4e6e39b4e6c39ace663990e5a3964e58))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x4245087420507d41f107a41cd07241c505f417905d403500c4029005401100340050003ff8ffd3ff0ff73f8cfda3f60fd73f44fc23f00fbf3eecfb73eccfb23eb8fac3eacfa53e50f923e44f8d3dfcf7e3de0f773dd8f713d74f5c3d60f573d4cf523d34f4b3d28f493d10f433d08f40 else 0x462d189461517d45f117b45d516e45b116b458115e4571151453d14e4525145450d13f44ed13544cd12f44a5126448d1214465116443510c442110643fd0fe43f50f543cd0f043b90e643950e443890dc43690d7433d0cd43150c342f50ba42e10b342b50a942990a542890a0424d092) else (if page < 21 then 0x4ad92b44ac92a74a912a34a8929a4a612974a5928d4a212854a0d27c49d127349c926a4991262497d258494124e490924148e5238488521f4849211483d208480520047f91f647c11ef47b91e847891e1477d1dd47611d347451cf471d1c5470d1ba46dd1b546bd1a74695199465d18c else 0x5011403500940150013ff4fed3fa4fe53f84fd93f54fc13a84e9139c4e5d3934e3538a4e0937d4dc93714da93654d913624d713564d513484d1d3464cfd33b4ce53374cc132c4ca93274c8931f4c793164c513084c192fb4be92f84bbd2e94b9d2d94b5d2d64b2d2c64b152c44b0d2b9)) else (if page < 24 then (if page < 23 then 0x526d4995261496524948f523148b5229489522148752194855211483520948051fd47d51f147b51e947951e147651d547451cd47251ad46a51a546551914635189461518145f5179453513544c512d44a51154445109441510143b50e943950e143050b542b50a942850894125019405 else 0x550553e54d553254c552c54a95295499524548d522548151f547951d547151b546951954615165455510543550b5429505540d4f353814df53794dd53554d4534d4d253254c753094b752d94b352c94b152c14af52b94ad52b14ab52a94a752994a5528d4a252854a0527d49e527549c) else (if page < 25 then 0x5a0967e59f567659cd67259c566e59b166b599d666597965b59616535941648591d6465915644590d64258dd63458cd62958656165851612584561057f95fc57e95ea57795cf57395b556c95ae56b15aa567d59855f957255b5568559d565559155e55615555549551553954d5531547 else (if page < 26 then 0x5da97695da17655d917635d8175f5d7975d5d7175a5d657585d557525d457505d3d74a5d0d7425cf17375cd972b5c997245c7d71e5c716fa5bdd6f35bc56e35b896c45afd6be5af56bb5ae96b95ae16b65ad16b15abd6ae5ab56ab5aa96a95aa169e5a616955a3968a5a1d6865a11683 else 0x62498916231886620d87b61dd87361c9871615d856610584060ed8286089819605d816602580660117f15fc17ec5fad7ea5fa17e45f817dc5f5d7d65f517c55f117c35f017be5ef57bc5ee97b95ed57b05eb57ac5ead7a85e797985e497905e3d78e5e317845e0577c5de57755dc976b)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x66899a166659986651992664198f662d98a6625988661d97f65e197665d596f65a5965658d961657195b65659586549950653d946650d942650193f64ed93664bd92e64a9925648d913643d8ff63f18ee639d8e4636d8bc62ed8ba62d58b062b98a5628989c626d89962618976251893 else 0x6b3dacd6b29ac96b1dac46af5ab76ad9ab16a69a966a51a906a35a8a6a21a866a15a7c69d5a7269c1a586955a51693da4d6931a4268dda33689da21687da1e6825a0868099fe67f59f867cd9f267bd9e7678d9e267819df67599cf67399cc67259b866d59b466c59ae66b59ac66ad9a7) else (if page < 30 then 0x6efdbba6ee5bb26ec5bb06eb9bad6ea1b9f6e75b9a6e1db866e15b7f6df1b776dc9b6d6da1b676d85b606d7db5e6d59b556d19b446d0db3c6cedb376ccdb326cb1b296ca1b236c89b216c71b1b6c65b136c49b116c19b056c11b016bf9af86bd9af16bc1aec6b8dadb6b65ad66b55ad0 else 0x7355cd37329cc972d9cb47291ca2727dc9c7261c8d721dc847201c7871d5c74717dc5e7175c5c716dc5a7165c587155c3d70e9c3670c1c297099c227075c1b7069c19705dc167049c117035c0c6ff5bf06fb1beb6fa9be96f95be46f79bdd6f65bd86f55bd36f49bcf6f2dbc76f11bc2)) else (if page < 33 then (if page < 32 then 0x798de62794de517935e4378f1e3b78e1e3778d9e3478c1e2f78b5e2c78a5e227885e1c7865e137839e0d7829e04780de0177eddf277c1def77addea7791de37769dc77719dc376b1d9b7629d7d7599d4e7535d4a751dd4674d1d2e74b5d217459d157415cfb73e1cf573cdced73a9ce2 else 0x85ca171856e15984aa126846611483ca0f1838607981e205c816605380da02a809e023808a01e8062016803600c802dff87fa5faa7e75f8c7e25f867d95f5f7d45f507d3df4e7ce1f367cb5f2a7c69f127b71ec27acdea57a65e967a1de867a01e7e79f1e7a79e1e7479c9e6e79b1e69) else (if page < 34 then 0x8c9a3188c5e3168c563148c4e3128c3230b8c2a3098c223078c1a3028c062ff8bf62fa8be22f28bbe2ee8bb62eb8baa2e88b9e2e68b962e28b7a2dc8b6e2da8b562d28b362cb8b2a2c98b222c78b0e2b78aae27989e224f88f223488c623088ba22088721fc875e1cd86b219d85de173 else (if page < 35 then 0x8e1e3808dfe37d8dee37a8de63768dd63748dc636d8daa3688d9a3658d923628d8635f8d7a35d8d6e35a8d663588d5a3558d523528d463508d3e34d8d3234a8d263488d1e3468d163448d0e3428d063408cfe33e8cf633a8ce23378cd63348cca3318cc232e8cb632b8caa3298ca2327 else 0x23fc8f1a3948e4e3928e4238f8e3a38d8e3238a8e26388))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2253 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 13, refAt (2240+i.val)<9213 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2253) : refAt i<9213 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4159, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2253) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 4159, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 105624002849476701 492729595271938 211464542523171274 202600885275136778) (.w4 202316305123844786 315750609078394750 90708526105171862 316873257599836970)) (.seq (.w4 317055999872541462 79166222385488389 93102347613309394 314344050140185058) (.w4 109283971860336850 211464542432994098 202034834537516034 211326961903930270))) (.seq (.seq (.w4 105344537916282374 91834542193969682 67598854564553518 67206460924562094) (.w4 106609375448075238 71208677744534 202178672730383082 211325995369567862)) (.seq (.w4 107319469947983366 74515564274010 242843264442761258 283662448758951894) (.w4 213713030905796470 207523592193777010 4861587492116086 67211421660020750)))) (.seq (.seq (.seq (.w4 210897654168356754 316035700306289458 315331978714221490 297737794203915902) (.w4 219207814521097190 43700315193017850 210480359248562790 202594915354612490)) (.seq (.w4 212449412876015194 82826814642916274 65205805930583914 242843869840607054) (.w4 234542540067637866 300265482354754754 68195407070304194 316873785864692530))) (.seq (.seq (.w4 207386226349378562 202316305123841650 315330999264155402 82833647840991094) (.w4 316732485748204310 71676854575919 284503437633589462 219201140031690778)) (.seq (.w4 66218313310084098 316877535502862154 212452904594377234 171494670628496150) (.seq (.w4 202175584910775814 104644496795833946 305163704843313922 210899689809969610) (.w4 198375938994408350 301958391091602219 30189103961677310 27798838668755562)))))) (.seq (.seq (.seq (.seq (.w4 107174241199923998 313775572543674062 34413831417831910 42854996875346810) (.w4 305892933173316642 16123756320722126 197953713401045778 211605267127145982)) (.seq (.w4 202594915269282802 104644655708971698 283656805086727094 212452874616248182) (.w4 315331987304155442 43983026270216634 109285930611316430 287184133120787074))) (.seq (.seq (.w4 70383802194046 256213097918693514 212452573889372182 211464125912654634) (.w4 201331159980641242 23717485963319050 315330999461020018 316774537859635062)) (.seq (.w4 21468576748339589 307019443145351126 14144480519455090 23714947807641602) (.w4 17944878021673578 309807732453474322 305894273255541358 107178093785581794)))) (.seq (.seq (.seq (.w4 207100447632070330 198375938994408350 62953662652420250 309835476930332874) (.w4 202173922539801042 43420441389930094 71708638749854370 307019443022926062)) (.seq (.w4 262693061302755858 90433412167047242 42998543391330654 305049315903999010) (.w4 14144931505177554 16123206297518418 210899689723994898 303785169396765450))) (.seq (.seq (.w4 202457021138150066 13018941472315146 211326961903936278 316732258310886918) (.w4 94507639408336919 69034437666735846 218817775634288758 142640723923894529)) (.seq (.w4 269168312979491638 101544316207956150 43981824468781798 21183554023916146) (.seq (.w4 107171835790563022 153618960976906898 218785795138593270 207379989970494166) (.w4 11892715243771482 26532257139851666 283665171660997366 23717460280809334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157699613455614410 200481039654754379 285768322870870030 105489192305368982) (.w4 287075289977782642 59040907760965869 20481992654655110 72695437769507386)) (.seq (.w4 43981824711525886 83952482393590374 107178286985446610 301952700152225758) (.w4 218779717930915490 210477726492985906 207523570719331082 11898801096687986))) (.seq (.seq (.w4 26670563743564178 211325995539562498 16115166216132102 21291354502791802) (.w4 221738022515048962 305893349712658442 198237434892190486 14144441864749426)) (.seq (.w4 23714947807641602 15129874861302263 13722332650215582 105489196612392450) (.w4 19499444672233930 231027650395308342 211182650755454418 13018941473101686)))) (.seq (.seq (.seq (.w4 14144441864749690 200058685456029771 83988315266810254 231448904906899849) (.w4 218778987779398054 21884694482059718 305893169348280922 43000110992663254)) (.seq (.w4 305049315903999010 14144931505177554 315885784654741506 303785169396761210) (.w4 105485941018796722 283666052141351586 315750609078395650 129799958194496298))) (.seq (.seq (.w4 46804099253731890 134478967421732486 272820692798873586 199925709244146398) (.w4 15974703645393786 106186793593930046 26256305459501978 42855254829900362)) (.seq (.w4 211605267127277058 104647593378515954 283656805086727094 152668149626640246) (.seq (.w4 94507119732393725 147283888486812114 222682169237509746 498699521294790) (.w4 283235048133174054 211041909220253626 207523570719329242 283656805086727070)))))) (.seq (.seq (.seq (.seq (.w4 150103014768842614 72692482612831015 95913957917002402 205407689330460634) (.w4 94655622547707990 148834431689624210 9086937488753222 26530328766386342)) (.seq (.w4 106754618531185382 201331147103868542 212449571790198382 91832025059232266) (.w4 80017528261462 198375938994413538 150105802115318434 316732258285981938))) (.seq (.seq (.w4 315327151170069270 85366372923900163 273952652976654750 81559880850282582) (.w4 93662132128253434 9080791599090282 80017528261170 171495065765486562)) (.seq (.w4 312513775781350402 211325995369567834 90430319543522822 83255044219670698) (.seq (.w4 157565254267249450 32308553263981314 23715570604900354 233844663675427607) (.w4 31314973959329274 252280308234886091 99150911353981206 198374723450506002))))) (.seq (.seq (.seq (.w4 316630647868036734 219201526519373341 102114709565415150 85786944618433074) (.w4 22448305975267458 150099290855902162 289010915737538802 211745974649162046)) (.seq (.w4 202600885359153930 315325536161175130 99686993319633678 85786742676458102) (.w4 135605223773117438 22169489498116454 287184132876862078 4433379059630094))) (.seq (.seq (.w4 211886724834204786 211325995369568122 84766847891740166 104077964742691542) (.w4 107315614118906090 109151532472672242 243412622446101606 32722421859033822)) (.seq (.w4 304353582449623042 198091341352206978 211464521048856066 202600885274613630) (.seq (.w4 207523570723791538 211326961903930270 316026753902122502 316732485748204302) (.w4 113759719735760790 79135274 0 0))))))))
def a0 : List (Nat × Nat) := [(2245,72845344233740929084014624),(2039,155183714611669943410376543139309560111115),(2173,16991874553245359623697194062804692215737291653131),(128,1017861414292269107843890419537206212159859038799960355178475057070092),(1554,3163296806433375933192138886908307045386705044486725320715),(596,27589188750532620298273033147944398133903051005964),(1733,21104009734156040391190265151717916704),(1778,155956153655269718189408284),(2249,1260294294253749757028716388425),(2250,72845344571524095813361696),(1791,21559446406446555434655644891767305031203542130720),(2012,596749668410446423066719821856),(603,54407676169780426470514704)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200482890850967633 15977160521359898 288019499966071102 26116130611855694) (.w4 211185889168400978 105488921725963226 31314905153470834 4441049978571606)) (.seq (.w4 104639046561628162 211325995469054394 62947434950759942 88456395559733450) (.w4 202172857387654346 196962567089526382 284931796191221314 633806196638206))) (.seq (.seq (.w4 27796510796611594 105491430064849690 28647243976245618 76639278334938226) (.w4 20055717114355590 26532257198711318 312510850810189306 11892581911694258)) (.seq (.w4 42998809628443382 115197154030061934 252133738240613142 4441050166135314) (.w4 315745279094620162 283662861251447710 211886342672163586 5277854475592470)))) (.seq (.seq (.seq (.w4 76916509971123314 97610822009030702 21462963066834066 102107639854599362) (.w4 256216113089022514 287174847140659398 202035122214344582 198375938994411126)) (.seq (.w4 243970963750322850 316732485884911474 315325536262365974 7811567411765690) (.w4 12183162479255446 17663214091706366 70375186960102 4433370474029594))) (.seq (.seq (.w4 256213098000091990 252839044725673754 84938323386106486 252133738240613142) (.w4 303788321987696518 104644496795837106 283666052141351586 315750609078395650)) (.seq (.w4 312552443173473202 26533700315711477 309838101082481174 210903254755643742) (.seq (.w4 106755438833634270 156471222911964786 91837900642919057 43002542005622678) (.w4 26670709702200354 210481677716226386 107599043462371194 201331159980641282)))))) (.seq (.seq (.seq (.seq (.w4 198375938994408350 72278336323912354 65796109480823002 44545916958608362) (.w4 65655363550119770 315328508274088386 197956943280145686 135575031372122430)) (.seq (.w4 135851635710822790 156437434431113594 316029279265686142 44551113869691142) (.w4 232007753217672402 312510133430322454 315754221047187986 201331142706272010))) (.seq (.seq (.w4 197953713576289026 117025457344127747 306456291260669275 105623993965153494) (.w4 19493415619597894 36947205154472630 60025915419987186 72692233478407918)) (.seq (.w4 79876652908610802 110696505000264922 12882713701717854 211323392791481570) (.w4 114496391572037662 198094450979182082 53130714947420855 261843031263183231)))) (.seq (.seq (.seq (.w4 116038374930586506 10066142778035338 248091443616353582 118573664049503845) (.w4 231873681469414282 1337124258383030 27937239695032330 85505555665985466)) (.seq (.w4 214983065635458022 78047447968978638 202738534778080490 53128709048437658) (.w4 112382468611050634 71616457015578 55809898220036030 43841069894534770))) (.seq (.seq (.w4 266347043225930070 212022355540379870 210479349853391946 246824424119274462) (.w4 26395329274118657 24700500811121094 27939949929496590 284509553653915178)) (.seq (.w4 107174206775433178 265086745391863714 106752604010512742 116044482500957822) (.seq (.w4 112382331212467274 211323774880653346 198374723354041746 231873681479605131) (.w4 3870523634942822 359834765688870 27937239805132814 214844458516946474))))))) (.seq (.seq (.seq (.seq (.seq (.w4 207661434886100950 89869259464054862 116327065540954634 79871091132668810) (.w4 47359936600148426 43700340953515518 26671001772295410 43559599128117650)) (.seq (.w4 212021028395615470 114493324818325438 116041488785542250 210901549652446474) (.w4 198374723451292638 10206657107796410 10063046106611994 53131834837803778))) (.seq (.seq (.w4 57215941848406062 213712326545180246 25262798015236358 212446427869940694) (.w4 81706970645469082 202741476674831986 102811575298135902 231584342493438370)) (.seq (.w4 7952941588876286 37930095384922734 299000068951966902 261850556023504902) (.w4 27658204271281082 289294589856908054 198234797710973702 106752668616693614)))) (.seq (.seq (.seq (.w4 9781558424701954 248059167004754214 109010455711777058 14150566657859618) (.w4 40885380710204150 279437682858295523 315322654328160482 109994938165468042)) (.seq (.w4 43989588797790994 259034861417335022 86906835914786278 109571304323385538) (.w4 198374723450506366 312827621934930455 35254760190057221 107743878368265374))) (.seq (.seq (.w4 33144763251889714 198235188382598038 303785169397553010 24459587679887394) (.w4 112558240240574273 119137202409638561 51300384350472870 227083500177136914)) (.seq (.w4 219205525288458050 285769783133018158 28501014333036842 43988297035875954) (.seq (.w4 246229360635742626 204145948308867578 112528291381051618 24417956406297738) (.w4 109989158249629866 106755438833637214 9925182131082878 82830499643064614)))))) (.seq (.seq (.seq (.seq (.w4 312789366640288254 303791491498711946 114780760351018010 75513051205176366) (.w4 281546683448231138 198374723450509194 54959322841914083 57634619335181934)) (.seq (.w4 242144997148789850 284080056984471014 104506924612652158 312789366640279834) (.w4 303791491498711946 279437682865774475 231725535182651402 284506933811683826))) (.seq (.seq (.w4 71208440365998 211041913446269154 248059166937257842 284087891225805090) (.w4 7993301542314018 108580099731162181 100419558856916998 97322286132829466)) (.seq (.w4 299004394161507318 55663787708189518 43700315173225698 57915239596623474) (.seq (.w4 229340329544849706 109144724766656690 211605258536681698 108160017693480834) (.w4 82824327674533506 289427029217315766 306183075505313286 290271372632851942))))) (.seq (.seq (.seq (.w4 10211038076928278 304732090683695874 19499123606619030 106611020658838786) (.w4 281548908343793774 54825650710579306 55804718442939934 203860994497774818)) (.seq (.w4 112521243297650346 106755438833637214 10344508286637698 312789366640279838) (.w4 306183075323513782 303791491498711946 271132113573150947 231162662580717950))) (.seq (.seq (.w4 111963679423273486 198374723450506286 229654880065754750 210476553891289225) (.w4 26360094602236682 110271213028049462 106611020493946886 226661013026185058)) (.seq (.w4 99855011350645622 44544740102840618 56085583526173922 111255602398561818) (.seq (.w4 229340329544717922 112519864617469414 105483239509925922 306183264578379658) (.w4 211183024585513866 248094278384686966 0 0))))))))
def a1 : List (Nat × Nat) := [(127,16991227798961845224294253985189570781998160822283),(1111,66800752515594172368535580),(2240,8892253934782828257312),(1878,4884202160593599202799637196869242126474854416),(95,1020129090191129673643125317660),(1753,176614984961608820825077859726389425204214358021095457),(781,34397932715755547284005388738871181328),(1669,2431069813007099372137626839973440539838349328),(2222,4198966399593030789410951579254800),(173,699660594210352937573034898423197745913890),(799,34397932686043172952426840196724785168),(2174,328066599644532620766998546840110804262928),(1720,154914517105964617716088945209366220794870860867715088),(1631,2308406190662988041753856267620580846108639248),(1762,12103649935173715006745268045972779407269349207337778425331728)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 10206657107794825 315322658349318426 272117275964251019 118574892360599942) (.w4 23292748009510794 112382331267124298 210901549533433058 272154367434625802)) (.seq (.w4 57633695940413033 78046326972029862 284122663036847418 110271213039197789) (.w4 111396095098028038 226661013026185058 57781863724031238 43418857613101846))) (.seq (.seq (.w4 55522642352997618 249037745241130554 281551493888281690 284081976968020326) (.w4 210481746540430822 198374723451295602 282715288388966018 23300680978473465)) (.seq (.w4 272125277706724026 303789438593991382 9781558245395354 248094630481953062) (.w4 69032161102336405 12878504820411322 282708970403335158 205411395881737973)))) (.seq (.seq (.seq (.w4 107600245955959558 198374723450510138 13862962725556815 271702983465306026) (.w4 203864804055392110 33574517607962702 164882688639697262 131809031035755362)) (.seq (.w4 202738534681483114 14150566742658074 245243798685287290 58057355767121282) (.w4 94928773818944326 88173357197494950 44264506372064498 43701427776324838))) (.seq (.seq (.w4 106896545726923990 53129795755774730 78040361349976655 211320600977934234) (.w4 160234662174433123 43982236981469026 171495052882019550 10485365016598022)) (.seq (.w4 285775843156234246 16680663037447162 275075787028636190 129550947575209054) (.seq (.w4 164878346461581018 43417946848036402 43841048325194978 106755821123477438) (.w4 9781558333219258 83255847245775142 289431878416407354 49298338121192966)))))) (.seq (.seq (.seq (.seq (.w4 282672742211586878 125328127161074990 210900157967699366 9781558245395354) (.w4 49579812978631426 45670652899296482 138281052741109038 164877822494183450)) (.seq (.w4 198374723450902366 9781558245395354 164916721937752834 282428242587230041) (.w4 282394844898595261 242420733861888946 69032590772608554 13863061562395006))) (.seq (.seq (.w4 207664845176119190 210898414382678970 104503772192907706 83255847246037274) (.w4 43983563981921082 43278102713664734 266347051816126922 212022355540379870)) (.seq (.w4 198374723354040158 12596497031038226 103374938835558907 247635580087639798) (.w4 107179025528723150 210901549690199322 12599288906978818 110309455576637474)))) (.seq (.seq (.seq (.w4 69036812551918013 246643464385142618 242420734114463758 214836628708728686) (.w4 13863061552175062 306040005856796566 110271110208619450 107600245871149414)) (.seq (.w4 202738534682004442 10344503903587226 211326171467293442 71616461341074) (.w4 49617448908693438 58055861162411570 50455727498660678 43278102756002442))) (.seq (.seq (.w4 84092004395977162 79876652908348650 210479384244192474 45675368887421918) (.w4 24706899513279974 69040029619786254 218926541397887930 83252411458983694)) (.seq (.w4 43841069894540090 266347051816126922 212022355540379870 198374723354040158) (.seq (.w4 28506198345028215 166284630555427786 108160043488187898 26673080789172518) (.w4 71616464225146 210480398098833342 157947722069119754 24702652643613486))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214844067560235442 283099795254876118 246647523036432890 306037678036160978) (.w4 106752668616426982 10347394596148862 26673080789172510 245244344412340226)) (.seq (.w4 101545239668917634 95915495310427362 44546105901778130 43701427776324846) (.w4 106896545726923990 306070246702387978 211880608712687941 69737574192355202))) (.seq (.seq (.w4 144328607195006998 143069026519028342 282953212331366750 45678654511320674) (.w4 10206657107793770 83255847245775126 285908209752411062 47359679035941306)) (.seq (.w4 70722419742934242 210479384243930322 282363926677754634 271693736432436146) (.w4 13728461408245210 33572228400881558 245241260459893234 88173374377888582)))) (.seq (.seq (.seq (.w4 79876652908610802 210479384244192474 16120496332803038 196862997972844902) (.w4 246928186355293761 285770835439060470 136730552318629338 79871091132670458)) (.seq (.w4 40885887541250886 43700340914717562 43559599118288098 210901596934964446) (.w4 303785169397550046 9781558333216382 210480398109573414 211323392791483146))) (.seq (.seq (.w4 13869688740684283 14145257931610470 35122711390912814 106755434563437246) (.w4 9781558245395354 16117768878227750 211323392791478630 87470265857049530)) (.seq (.w4 44832687612036490 501998040582058 305755391320064794 303782300297265546) (.seq (.w4 210898929525260746 107741460285822942 57351851555981027 31175460452244802) (.w4 642735443086790 305753458358550542 71208675246890 230883755992614626)))))) (.seq (.seq (.seq (.seq (.w4 211605267030939942 104503772287142898 201612608982155558 10066387591171494) (.w4 198378322553143654 306037372880492406 62036484294770970 125892803661991469)) (.seq (.w4 101831946111879978 44263299496741094 58196731905639642 107455462562006638) (.w4 224688351765532214 352803684555526 262124566373269510 45671207090593722))) (.seq (.seq (.w4 122937853258039654 201753342214081914 198232014572560890 171495087241238386) (.w4 104503772287142898 10063046106611994 211323392791487234 283094993349419515)) (.seq (.w4 45671924213554862 106611802283476707 158790141324499958 168677000329106038) (.seq (.w4 166817022820549658 44827112834671126 165297711277868490 290979913368018122) (.w4 285768340063066354 267618881885637114 84092541416708174 55805281095845338))))) (.seq (.seq (.seq (.w4 44262303041651850 44121204787840210 212029751474193614 145034021295686090) (.w4 164883307164798470 303785126447880042 9781558333216382 83255847245775142)) (.seq (.w4 171495052912958346 166251190849181190 69031753208496478 284509472319669018) (.w4 207661434765514710 245241260458973262 102951175732659474 43420442218661090))) (.seq (.seq (.w4 44404037015373006 43559586307710354 210479349959169930 306074906716867550) (.w4 15552087316306277 103374058382758150 239189857828544246 109142676271339258)) (.seq (.w4 79870171861027806 44264506371278042 274375260620784870 53129795692594738) (.seq (.w4 245241256253394698 16115763159566986 43982237048312010 210476691456591070) (.w4 306073184460018442 0 0 0))))))))
def a2 : List (Nat × Nat) := [(1933,18819119641159412690112498860444661649680753688592),(2018,1269059724223539822829754856543390532473093823114940497936),(1762,4888568321885947215164610162729018),(2008,563547646793086536909438490533914714120222),(2006,109412472711127444796858413),(783,474680861664167162210841912295488183184150885978410930958809669247934953339530168700544237598),(1181,732911280834886335043272548393),(1640,15712558868787440195126276276331192672820188692513),(440,40561264732484470919579387654018401007142469509180),(714,563557782339029229727714353738723168174110),(1171,2687520223158239309419600442326941225013690402),(2174,3825075926530229970863403661044814369836826640299933371506539584369026903224185192464)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 272512302504550905 156854321202142570 79871091132670458 43981798739610438) (.w4 212022364130182374 123783180259889090 106896558515884622 104503767992175602)) (.seq (.w4 10344503903584546 245242643632685342 164915205896476510 39758351218049625) (.w4 199926323170181342 289429889847203330 305867087245153798 106749876904337906))) (.seq (.seq (.w4 9781558245395354 40887485224386854 198378322449211898 143454599579244406) (.w4 259315503243658978 23714664357366774 9925182041692010 289429889752039702)) (.seq (.w4 245243798685292406 43841069872252466 198374723450509194 226805405446737403) (.w4 131801300182961086 234121809093787962 25263145811771398 7812144031269534)))) (.seq (.seq (.seq (.w4 285776809542222746 214420111287326258 198235188548278350 106330361654351730) (.w4 70731865727010 43982237013450686 44404037000955102 266347043225930070)) (.seq (.w4 212022355540379870 198374723354040158 206963734556214171 210896116513179362) (.w4 109004373843839966 93944337260940238 43841069872252714 198374723450509194))) (.seq (.seq (.w4 106614649913909679 107180653421599958 207667542144914038 275075787028635114) (.w4 129550947575209054 12746000632319706 83252411447187306 43423964320566222)) (.seq (.w4 14144480514344142 49617448892039170 43841069860063106 212022381310970314) (.seq (.w4 303400894438119262 45671404516345201 303363828844270026 43841069846171130) (.w4 171495065765484426 10206657201903110 315322649759383834 287148919646259518)))))) (.seq (.seq (.seq (.seq (.w4 289427368746222770 251681728299210246 87054990825819118 49048520118306410) (.w4 259312647026836782 124626750462428434 303365813173294790 198374723450902366)) (.seq (.w4 10206657201900530 83255847245512986 103371789632508494 211220063787802) (.w4 105483471239323538 197809784928016234 49016197411837390 143064271919318318))) (.seq (.seq (.w4 45670652894578050 149397175489861514 210477945672109502 303787922531096426) (.w4 9781558245395354 159636528872497922 246651710503981686 283102432413946482)) (.seq (.w4 214701594979402110 210901807315487102 245241260548230106 101545239668917634) (.w4 94928975682274530 88173357197494950 79876652908610802 210479384244192474)))) (.seq (.seq (.seq (.w4 45675368887421918 19210999035168230 284642036241596738 15699211713191782) (.w4 77758314906976570 214260985301170 278878190091829642 307582826869234558)) (.seq (.w4 89868185810051002 53131299002321910 198234797699304414 108160017633974130) (.w4 9922304411506302 315322649759908118 14144480602690126 285908209773380474))) (.seq (.seq (.w4 58055861294932410 44545281268581602 43559586307704046 212022372720773462) (.w4 289427029362022238 94963112238323206 139401236001921381 270711683567128450)) (.seq (.w4 307306553114953642 106755821129897742 43701530835883650 43841069887456470) (.seq (.w4 212022381310970314 90429890184419166 11329954085769083 228769253364534182) (.w4 210899389078504262 10206657018402674 105483054621589786 211323392791478630))))))) (.seq (.seq (.seq (.seq (.seq (.w4 31314407048413642 102112943039679474 11048371738971166 493004263720122) (.w4 34277577990802298 212874580356571686 90428090626149366 197953713468673918)) (.seq (.w4 104500885982877186 10063028926873890 34410747700650754 245244344412340226) (.w4 266347034635733830 212022355540379870 12601238725007198 16120891494834210))) (.seq (.seq (.w4 208926332874295947 81277564098912374 90426454121973010 94931900638760546) (.w4 202738534765631338 10063028926876570 164876508309824258 43982936940807730)) (.seq (.w4 171495052882019550 50174577900230150 158827330266794118 85781979750533034) (.w4 138279734164916746 210895618149650098 10063033309926906 43422546789344002)))) (.seq (.seq (.seq (.w4 285908209752409294 55803928337260986 43841069887457554 212022381310970314) (.w4 81035662836701022 162482824103010553 80999344560869358 212022364130575922)) (.seq (.w4 198374723450902366 315322641169583002 81841328823964238 85781206644360426) (.w4 127869588137904650 201471871529323854 94965160925271914 282676272700793081))) (.seq (.seq (.w4 275045160529237866 294073071623937118 146301015165045126 83253708539109494) (.w4 55803928149165266 212022364130575986 45675368887424862 68470211912179831)) (.seq (.w4 45678237900935734 43981979164546922 171495052882019550 282675326926689798) (.seq (.w4 81003347471830842 9781566923151210 212022364130575986 9922300172765834) (.w4 198374723450512130 493249096354047 285776856763799794 108160043403905530)))))) (.seq (.seq (.seq (.seq (.w4 315322658349719994 289427042109295566 292417808400848390 218920434039201721) (.w4 210473405822214262 9922304411503578 289436267686330646 71324571211270)) (.seq (.w4 23717511918591934 162343581456962103 228487924396921298 105625591905194378) (.w4 45671932829572690 245241260458972666 93944766751902014 43419347002000610))) (.seq (.seq (.w4 44404037015373006 198374723450509194 136729229650103958 210895850155217418) (.w4 70667253910426 10067762060009406 245244344439734554 106333226368571230)) (.seq (.w4 46655973187619070 50174577971922842 158405117800024198 81284234007611306) (.seq (.w4 164737252441000326 83253708527048554 55803928149165266 43841069887457554) (.w4 212022381310970314 198374723450505866 273103575576839442 146300572746975622))))) (.seq (.seq (.seq (.w4 197953713444032906 198374723450510138 160198469473601854 43423951288865354) (.w4 93944766751900878 44546105902302434 210475810988295406 299107375644873482)) (.seq (.w4 137152765018965294 11894789673127806 303788304889741314 245235371968891802) (.w4 212022364130577006 9922300172765834 198374723450512130 151226797215615231))) (.seq (.seq (.w4 85780892992217338 149397175509520138 81700978963056894 43418874560972338) (.w4 43841048366482658 210477945477994378 303787922531096426 9781558245395354)) (.seq (.w4 52253825473511710 81035877674588114 80997033790735901 235669998863451538) (.seq (.w4 245241256164134102 112384938367850334 131842278328437866 276339739912243345) (.w4 208933117640803818 81285282107952086 107737289938772474 140875726))))))))
def a3 : List (Nat × Nat) := [(2174,2535583482824643593374684340895778),(894,10345920434981239449803628831794113582001160991785409738719265),(230,6019017117368295412955117993607772377139874894365138580399251441156603928),(1842,1918034247200560573829301853771133390055292961),(1016,18942979716786458932141348554419716112),(674,4888570807739110399942082399797272),(2077,263419687575353565204686895313716034644870447682134050),(1165,1483636039895621762580264875385434132956416185939796533282),(1122,8113560591430203423921278605688848),(1171,40047172057006348809982017746940469308),(575,634354127477297256625053117619031036198936),(936,12866243795532120810161885822511784605707518038896583047779971271927988240),(357,2722020398600307910484579993383198706611744578965755887644),(1074,19166217691275953969268814759522077356438010685384862986101052331678325486395918203468647389527994628428781666338)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 50319920732641357 106333355158083066 245243798685287290 101544466598921778) (.w4 44264506371540194 43701427776324838 106896545726923990 151260942246810378)) (.seq (.w4 276200892357352865 107455870603952798 31182732018131450 151225706340227998) (.w4 107600267527915414 112379200229149658 12737041301569818 40885196194258978))) (.seq (.seq (.w4 67631847401521154 266347034635733830 212022355540379870 171491891784649802) (.w4 259312372186682886 303785410046528694 210904749184193102 115616355760246987)) (.seq (.w4 209073683406362474 23577152361663742 285776809738570710 218923706619726382) (.w4 151228643954857678 202594872320396962 112379191551527834 106327471057862938)))) (.seq (.seq (.seq (.w4 11898766928970090 245243798685287290 101544466585814578 52707565966918882) (.w4 44264506371015890 43701427776324838 210476292024632534 109007238647319518)) (.seq (.w4 248053317423664362 10208499742870754 250130317392028418 262968033684556666) (.w4 106608658357879670 32583999179129642 210479015102587386 211605267127277058))) (.seq (.seq (.w4 198378322448944114 105631724064708470 250164173380330014 151225581786044074) (.w4 248050139003688574 14144416185126114 303790593841103738 43982237013445814)) (.seq (.w4 44122553444926686 10208499563042698 171495052880978690 23996387224294918) (.seq (.w4 224687415302226542 285776856851611870 307303593696370978 108160043487922438) (.w4 289427033596297510 90426329525983094 68331480238328198 44122553444929186)))))) (.seq (.seq (.seq (.seq (.w4 43278102708684250 212022364130575922 303790593841103186 9922300028325002) (.w4 151227437130517402 248053201324674274 198374723450510138 210904749184193102)) (.seq (.w4 216955061231716595 106896545720113806 227473587504878346 276908616982661302) (.w4 107735593383431106 197949736442599502 202594915269285378 12739987648086310))) (.seq (.seq (.w4 34411129995993122 79307543974840194 44404037000955842 43559586307710354) (.w4 105064153651416030 44264506453460886 43418891743724774 43841069851935950)) (.seq (.w4 285908209752414090 10063029022826938 164033092565926170 110693528655433930) (.seq (.w4 171495052912958346 315322654198797830 21744587344811882 32580967134199818) (.w4 211182650924801978 198378322536106994 216956215510013814 25269682852010062))))) (.seq (.seq (.seq (.w4 202595636788005106 10063046106745754 12739987553062026 31314454280609826) (.w4 55811685086068738 43982434397652866 79307183195489502 43701427568575698)) (.seq (.w4 44122553444926678 116323152719845258 114493488118436406 210480398046923850) (.w4 10208499644699402 286721471658926850 118435670977224326 284503957406682414))) (.seq (.seq (.w4 107180155168562702 218923500647159482 13722951125634038 202735652842837498) (.w4 211326171377634254 11893647099104482 71547744747922 93949757564329918)) (.seq (.w4 44546105902302434 210476292024632558 118574093640602378 107741849886103402) (.seq (.w4 34272801811014174 116323556458698398 151226049900513802 285908596288455546) (.w4 116041553207959586 211323774927575946 315322658349719994 198374723450510138))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43842663284773455 53134872264908406 136730848778719698 22589069258329558) (.w4 171495065765479062 50177983874700806 53131019844783818 77765903155567666)) (.seq (.w4 276482955835805518 44545633472026474 43701427776324846 198374723354035414) (.w4 44826377300577206 128990106535135146 49612505314824818 212022364130575922))) (.seq (.seq (.w4 198374723450505866 85781030359174991 132367827760779866 85781030359178935) (.w4 146300701632434182 137857440180637703 210903568193101666 43841069854033458)) (.seq (.w4 171495052772972426 107741901522179590 105062641949286942 282675430819041058) (.w4 138278664795656006 137855520392676626 197953713401037446 83249473605670402)))) (.seq (.seq (.seq (.w4 212022364130575986 171495052825397898 137612528317571106 161216324087517649) (.w4 45671932990391822 136730848778719754 135468556821695442 276619896441864194)) (.seq (.w4 245241509602070350 212022364130575922 198374723450505866 14145167827308551) (.w4 285908209751228754 22733508900884234 43982168192909946 151225328390702302))) (.seq (.seq (.w4 171495052912957290 116007048510510598 25548026928235130 104506855987155534) (.w4 10063028926873890 634290587542274 199926323170450182 219768303508461986)) (.seq (.w4 211182651000822542 43982769370631154 171495052882019550 2322594960741894) (.seq (.w4 197953331130466706 2363385394435562 210902215357301161 197531097374201714) (.w4 232294665779845579 35536321301384166 70478280327950 157982003422494786)))))) (.seq (.seq (.seq (.seq (.w4 212022364130575746 171495078650779486 202600885275137542 9781558245395354) (.w4 46797742664262402 305758293412385358 27515164706676630 31315051084316678)) (.seq (.w4 213437517258890366 205274214771919854 35542364243171014 303788313398019558) (.w4 10344503991670398 164875395882754818 137995480526652403 12174984621234895))) (.seq (.seq (.w4 24137078686810862 106753574785194702 231164118751550159 157985014269156046) (.w4 49612479405557778 43841082725827826 106896545726930234 82830198982251274)) (.seq (.w4 31321518245250354 230888399045459970 198231971438199486 57741960170114034) (.seq (.w4 157984747769629502 121953438261250218 171637955054995878 201753342289057482) (.w4 211323392555024810 10206657107665338 315322658349318426 164875395762034582))))) (.seq (.seq (.seq (.w4 12174984621229043 166985659432239854 102249038801212106 91833863388208810) (.w4 243691812387233542 209494148914683790 157985014069401294 55804782901922134)) (.seq (.w4 44122544817898882 211323762086577374 303785126532420362 10344516876572286) (.w4 109003712517317378 284255626738468146 24425786102580089 126743224466476010))) (.seq (.seq (.w4 107459598643042226 205270864740948494 201471871604037318 303788317693124494) (.w4 10344503991670398 164875395882754818 138423911070532594 35544889608965886)) (.seq (.w4 164883590491742650 284256649025061875 26388650617668349 77902617196831254) (.seq (.w4 219770188963580886 171495052782800902 289426960491940826 49016248964158982) (.w4 125797686 0 0 0))))))))
def a4 : List (Nat × Nat) := [(1777,12866250512474190758289558662615751938247775762220263040441657019670478860),(1541,1530162936971617744602907879290314462096347709110384370668803673628718),(1700,479138842585071082634161466670844674916386),(1074,18819119641159413014809334018858530811868854059032),(1965,37635964417088980303923317593167638994459704918040),(1171,596749366179203224327651139649),(971,697672961512696458252066206000572245836816130049116566061154650308641),(16,85738694649224177999548404638117232656),(1650,498223567058511382754067623840221709492238),(1715,2685114038867988221295830519010963979387904439225736888348),(1025,128717282253106708416452662885520420593348972504162315),(252,1477479116319520289139709003084339502056813886444189122605),(2019,990424876883542730649206136972),(1028,818936616757465264788120374084199685664049565886382400302137861257066834720735265),(959,8113478887085416094962169555288080)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143169332188090109 281549303402012558 277747737528574394 43841069846171390) (.w4 198374723450509194 164877156630989106 202597801681551638 80439833810011122)) (.seq (.w4 241864428441766394 43841069876056082 198374723450509194 315328529749183450) (.w4 308254702350963278 14292854709617594 27515164670887054 11892684985794566))) (.seq (.seq (.w4 10344508198819698 122235583254528075 49611667864493686 17530571804481126) (.w4 123358012882228286 181763593816708130 189508588019717406 188804917814036586)) (.seq (.w4 184020010714207330 187116119497839722 186131747352286342 185286562212025486) (.w4 210197123420198046 184301455627326654 183175590079304926 182049733121086714)))) (.seq (.seq (.seq (.w4 181205329664873754 180501667992114482 179657260241196358 178672132181529950) (.w4 177686995532060026 176701867472262546 175857455426114986 174731572698224058)) (.seq (.w4 185850426982864326 196267307518333818 283802469066020378 17812099346405618) (.w4 6263778195472550 194710325877604366 32581731459596294 285775469725289450))) (.seq (.seq (.w4 107737517584094770 43983147596586206 281829622900138554 210901549435785222) (.w4 172901289563330430 172056834567377706 171493876059149074 202597371991886834)) (.seq (.w4 198234939427853822 189221868783078298 212589858314983318 164876495371179890) (.seq (.w4 201753337967220602 211322576666170978 195273572294530566 122095180942481098) (.w4 315322641193439250 301818392351247759 43982971305533746 135039125509178578)))))) (.seq (.seq (.seq (.seq (.w4 122098247329973558 107600233106052806 10206657107793534 82830495443910934) (.w4 281514579563450958 120299038445473506 122657155787071297 107594894438895634)) (.seq (.w4 315322641169588666 302940580117844558 222582864120453138 79736641506842506) (.w4 79449458328012394 44544740102833366 49892945054205146 210474342169118078))) (.seq (.seq (.w4 108162813717187550 82830495339058814 122661931867999091 299003264627054278) (.w4 43981794479901098 49330003685213394 277746865766598014 35539439197686642)) (.seq (.w4 107599863763769182 104503772192902106 315322658349318434 109006216362530710) (.w4 10207833981486067 91557983834046742 43841069876713898 198374723450509194)))) (.seq (.seq (.seq (.w4 248762849252447874 71101136045194 213429146384671018 234680150726216102) (.w4 201612712143691582 270290029508499046 46798361005464334 106752668616824326)) (.seq (.w4 9925182130954682 212452861556228374 44826484664798234 93247831031095598) (.w4 89867034748325190 52849510578722698 43981794491304422 49892953638634738))) (.seq (.seq (.w4 92114775755916670 35544339857350358 171495087143851870 303785169397552646) (.w4 10206657107793534 212452861555966230 35576431813138330 198374723511982797)) (.seq (.w4 105490394998541811 204986679477210610 313182352851408702 241161810355362770) (.seq (.w4 136445504105025374 64530004641913414 49612028450638446 129127987783730418) (.w4 239466174359209198 106896545726930434 106755438833636858 10063046107007898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203442265074239794 45672985064445610 315322645464417266 239505052463079866) (.w4 306603535467349609 144293522697947306 107740883677446602 12737475069682170)) (.seq (.w4 79033456410559698 121955289392154522 281411770023610790 201612712175014670) (.w4 120261612099278438 109002269400565010 106752668616824326 104503772192907706))) (.seq (.seq (.w4 315322658349318426 164876495394510742 26388289829110771 166567891991069018) (.w4 76352400371945922 219764846005394122 159989763196261130 244250531663518053)) (.seq (.w4 76773053822210654 99011827647843166 312932564954454794 99574077360771522) (.w4 212022364130577222 209353067844671326 13832340761941830 231027650395308354)))) (.seq (.seq (.seq (.w4 15980381533181394 21181659865350462 239333434066928754 70800417560934) (.w4 143060037287354282 211323392620954274 9922304411503578 218811917120241942)) (.seq (.w4 218781307103547229 235390886108536498 106898156289334950 10206657201900530) (.w4 10063046106611994 49611049201640194 72692778939647202 210479384244978930))) (.seq (.seq (.w4 270287774647784202 68476795222856270 138387320029907514 243695398667491402) (.w4 236654250655816226 263255701861240406 303785130686225922 9922304411506306)) (.seq (.w4 82833634780709158 49611285388137038 72692778939647202 210479384244978930) (.seq (.w4 142469557582500618 43982958601773762 171495052882019550 276485471459710470) (.w4 230037754871881614 147145001972074886 135046096209907666 61158472538719506)))))) (.seq (.seq (.seq (.seq (.w4 43981824514394894 210479384244454638 303785152302224138 10206657107793534) (.w4 315322649759383834 263285740973525298 125468456586781141 103091165914267650)) (.seq (.w4 107314952892517958 303785126447882538 202598776533090598 281411121365322734) (.w4 315322641257666146 205267055033915286 492956062029414 256638501569896982))) (.seq (.seq (.w4 81282816669976738 201753230504953458 108580124526483042 224688678197985866) (.w4 38070789838936422 492587651761030 285776857000648474 145312799182621686)) (.seq (.w4 211183041765250910 303785169396763634 9781566923150978 234682289430135078) (.seq (.w4 164880451050084038 105486464900732618 198375938890072422 315322645568881342) (.w4 84656174127288355 49613089274922462 69033106205776574 201469015460088798))))) (.seq (.seq (.seq (.w4 44263715207353954 157980212284561706 120655762286515814 86908678527848482) (.w4 240875885680203698 213854330961332746 205125187965886270 82825440161633994)) (.seq (.w4 104497896498337686 315322645555517054 164875052332682734 81277241778543295) (.w4 31176641568121138 287456322142411410 240875907151364778 125471188276546058))) (.seq (.seq (.w4 211605267114956638 9928180112362482 171630451605700902 202598776530212726) (.w4 281411121365322734 315322641257666146 205267055033915286 240912427491595878)) (.seq (.w4 26388650617668349 39093095141679638 52426310060939437 52708768761316702) (.seq (.w4 77764379414955218 106893796786769262 201612609092261786 84373718843886914) (.w4 94366098781313714 49892953639421154 106892229129083462 78616446))))))))
def a5 : List (Nat × Nat) := [(959,8113560591431384083096540183363600),(18,222257497682910052584166423578850922502639937835515937),(854,2497965250099993862480213661811890087996407836),(732,1544935863266180832822231483966735988790061387395541573662),(1891,234135039941474679422522198946671556403233),(1920,4908939873752114855685577503809609),(1456,15712558868787439992242756699892624962261667291147),(252,328066266668152255476925141686174140039213),(1554,15895748396027077971072809865636784591508198498337),(1672,89727778360572916462774561220775444625),(1012,2698673318349416306971200927904580412753125406),(1870,328066266668152255779894466352779815780397),(891,22016176818483234092314220912348976281057246126145),(1711,2687518856545503311535338076309940526710751277),(277,2596329188160481715034464943726633),(520,2011073982161634803286537393255865686200597068802670760980751011281957004835893881000770161311768),(599,6985379569264772167872114632408326209447167441646104688261779318223601680)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201612600415422813 73289800895990111 235390366359553641 106892358048745642) (.w4 87998351386154598 236515686471633526 106190122291104758 228773861838494354)) (.seq (.w4 70731682087802 121104997446655978 84375798629074978 45673032376716682) (.w4 86912749992089258 107595238186358718 104503772287142874 10344503903584546))) (.seq (.seq (.w4 82830499738878238 171635519777866738 205132051320608630 205270658518292094) (.w4 260162362443537722 119559114432775442 205272977717792090 35544249733682790)) (.seq (.w4 9925182225189874 164883590491865366 77758654319592435 263287901413247958) (.w4 228770331461228769 285205712005566942 263259060495254178 105628310633389710)))) (.seq (.seq (.seq (.w4 45676253703377290 149819237627404322 270292670920857418 82830499544635254) (.w4 43982434423866754 44545633472021726 171495052882019566 140675710766781958)) (.seq (.w4 304736673278136310 24700384836649878 68472063113108606 213431547270865194) (.w4 281407934518725030 234681155592981998 205131153599958422 158124716600792674))) (.seq (.seq (.w4 303785126447875058 9922304411506302 315322649759908118 113470685693024150) (.w4 281552400157974950 43982980003206782 171495052882019550 23577104068351494)) (.seq (.w4 227223915570338150 228490845110340854 209349172205521882 261810377688946506) (.seq (.w4 306042196195351526 66923929224153270 198234797620660118 67625683897620098) (.w4 64535497944271898 106333595616871650 211324350311504658 40885380705883654)))))) (.seq (.seq (.seq (.seq (.w4 219483345124887707 107320682236806678 279437858727731186 33567100290800542) (.w4 66930015192811702 40887704356717262 24417956411933770 243828087355934010)) (.seq (.w4 227083440221133510 211320665465627046 10344508286634970 9790114095890718) (.w4 164883590492004794 55803498843147214 43982833845602178 171495052882019550))) (.seq (.seq (.w4 313074053133080070 43841069876059970 198374723450509194 117172302256841411) (.w4 38639422277616074 116745382280626754 213431525701918698 99017350787045306)) (.seq (.w4 85786931685165318 114778433398966794 313076931805518134 106755833995270854) (.w4 10063046106745754 290280413665233202 10212738601780210 81701150833189634)))) (.seq (.seq (.seq (.w4 43841069894534770 198374723450509194 111995273110002375 306596620627938457) (.w4 92114123028497078 303085622415527102 106752668521536910 82824318996908954)) (.seq (.w4 9790114095897482 43982979854697682 171495052882019550 241159916336387590) (.w4 9927024516336750 203480494770290978 290279661948182949 117165395977211035))) (.seq (.seq (.w4 38632932582038290 287456940588603750 279437918928044714 243549348259104262) (.w4 229757589817068270 209353411493825726 204005219410578586 99573544779979462)) (.seq (.w4 210479384244454626 106755438833637238 248050130326064026 111956970757235198) (.seq (.w4 10203770854507506 230570551081247490 259731449244353030 33573881942573066) (.w4 284509553909367574 40887640060527274 86905723342619514 47077435293761538))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109009308764277306 10347394507544066 201747488327931798 109711136573822562) (.w4 211324698351829354 35545559742092806 303791491498709582 216245803240561939)) (.seq (.w4 79171801546427486 43983160222746226 299003131242415218 228777710339039734) (.w4 287178046887232378 105483239318165578 106754618519787358 10344508286637698))) (.seq (.seq (.w4 106327471223019418 109426745314448998 241158924021334302 306181975981627254) (.w4 315322654198793202 882949956903354 492622015044030 198797773257900654)) (.seq (.w4 28922509516283390 24004514331426818 213431800835678110 47085277742041510) (.w4 111255602429365302 171632714988199186 201753342289057482 106330589323531870)))) (.seq (.seq (.seq (.w4 35543785974734906 197953713576285702 211183041765250558 107600267527919478) (.w4 9922304411509178 212452861556228374 85786518236009038 99581323000089098)) (.seq (.w4 210479384244454626 140360011380626186 219908551300422026 270295896452043146) (.w4 99574077307554098 210479384244454626 230009791462970122 142501197432293766))) (.seq (.seq (.w4 23301604294591762 106470437626380922 212022364130577166 312971043646281566) (.w4 244963187017585109 228069921193400458 270290527659558162 49613213865154178)) (.seq (.w4 70722419742934242 210479384243930322 281514175988175626 312933819138903966) (.seq (.w4 45673143152380826 57916510918577819 77759685172992578 307019180999642018) (.w4 201612609101830022 304735522191773034 120401284212786070 119416074558704538)))))) (.seq (.seq (.seq (.seq (.w4 57741230025277726 78046120836924626 90426411213327718 121811940564077962) (.w4 281411134250225306 104503772103771442 25544629401356594 205132051323623014)) (.seq (.w4 312936069765731966 9922291438654030 107603080828223778 35536909468631674) (.w4 249042925169970567 123500816161244434 106471098975718790 312936069755770462))) (.seq (.seq (.w4 9781562684408818 303791491498705178 70587896071162866 69038710983034834) (.w4 124343411443959786 23011930154797938 131520890169789466 120545393292942246)) (.seq (.w4 201471875902410118 303785126447882942 9922304411506306 315322649759908118) (.seq (.w4 312966074308563534 312937375258714621 10212738746221554 224694539622261506) (.w4 285767472279520122 107599859493445566 76077027403861018 43982168126981606))))) (.seq (.seq (.seq (.w4 43278102722577630 65092916129472159 253259590833477898 202735652896185938) (.w4 68893541107567538 88736818404328726 85781846402965075 243125095896125130)) (.seq (.w4 210903460926131838 202594915354217438 107742031359183794 83248992532767262) (.w4 81699814991005522 50455727498660462 88173357197493506 210479384244978930))) (.seq (.seq (.w4 31145590113112842 28080403969548186 31314110738663974 71371749006366) (.w4 285914308627989754 210902545982623314 211464521036928510 108160043500771198)) (.seq (.w4 107740863313808306 83248992532767262 43841069887457554 212022346950183386) (.seq (.w4 243165249422038878 208791792826259993 243127260555446066 93944981499741546) (.w4 43981790169859458 307301643746481914 198374723450509194 243161963710450690))))))))
def a6 : List (Nat × Nat) := [(599,104090266961824479220392027980213257811176291618012750852011524112),(2153,2698718235621849870848680324825673961650372624),(795,4198966392339254510794292016152592),(1171,72845344571559831551942721),(252,181104626168135604624194668795146515925347033330057250),(1959,4315473258530825281367887130687789536040394892),(1940,27120120328740781835312366980297867759130870276160771429900364),(1727,812253969930814164503935651753324380413694783399482075996507124989968)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 45812154923686653 94090615403354879 198374723354036454 42300318122740738) (.w4 16255577211607398 107460752892070874 231977217065818162 50034120820989590)) (.seq (.w4 43701406109468454 280708524851661438 90711498246134054 245236471535175998) (.w4 125327130824611678 126317949752120078 107743885879646058 13018941585820626))) (.seq (.seq (.w4 126318546599218666 87335211539957886 208785414794446454 123782372774054538) (.w4 201612712143687034 198376909580736190 303785152314283882 9781558245395354)) (.seq (.w4 90714934128607526 125366949370857790 253264237835390565 120266705906900586) (.w4 88743411032065386 43419029209680494 212022364129920226 108162813717190494)))) (.seq (.seq (.seq (.w4 83248992565925502 212590459456522150 103093536789268955 68891316327353306) (.w4 164877792359286038 10203770710065438 125505939026289410 94092135708826653)) (.seq (.w4 55803764941064674 68897187551053366 89164926675949466 233414647044704890) (.w4 20056975692466746 76070946885012890 210476644097398990 68893541211900930))) (.seq (.seq (.w4 201753338001032470 234685815785722638 205272110208063174 52426318789643667) (.w4 43982077950100942 122231876821648770 104500847248346438 201467112656668990)) (.seq (.w4 164877792359290466 10203770710065438 122268976794116866 84375004127632413) (.seq (.w4 281406130731549938 119417187203222386 202594915269283162 68893541107567514) (.w4 201753677303317782 88741250808878690 44263458596621635 106469595767572962)))))) (.seq (.seq (.seq (.seq (.w4 119419587946679622 125329441544935014 210475454372709654 10206657201900530) (.w4 10063046106611994 278277024746251010 85499649896683242 198374723438843742)) (.seq (.w4 106188317425764626 267619891151047946 307022402159580906 116327623804262954) (.w4 106893345842333602 210480397900387966 110693447048172298 114498779481965850))) (.seq (.seq (.w4 53979275862415210 299391912802583874 85781846427899706 307303593654422826) (.w4 104500885970558318 105342317133758742 9925422503234066 285908209752412750)) (.seq (.w4 65942997557906614 45107702941157650 84091970035189210 110696505000789226) (.w4 210904749184191978 265120297605470046 116323062459991769 114498779440809890)))) (.seq (.seq (.seq (.w4 307341939274094442 118715209180454233 36944755949407498 21752010142190886) (.w4 214985195765039114 207659373201400094 118573264560265294 61716599203499242)) (.seq (.w4 275494245549147954 107600271823015126 10350392395238362 211326171450248114) (.w4 114498672003187786 60027680613538618 72693603572843730 79876652908610802))) (.seq (.seq (.w4 307303567892088026 117448846661061874 45958879708520122 43982168170761338) (.w4 210476292024632542 125333169573663498 9922291438654030 303791491586523426)) (.seq (.w4 50597358366002391 17381729534708990 352507402322590 107178158210089750) (.seq (.w4 13300901886760718 303785169330441206 289429859595392642 72693603729345718) (.w4 43559586307710354 276767879494699998 69876461573834010 116608493124257010))))))) (.seq (.seq (.seq (.seq (.seq (.w4 164882057368772870 212022364130575922 198374723450506314 112382073474321514) (.w4 315322654161961242 218885508261681002 297175562800011062 307303834249922698)) (.seq (.w4 276769348373515506 202600885421282970 245237841662908034 10066142778035338) (.w4 164874270508123418 43841069851936594 10207292677232522 171495052880978690))) (.seq (.seq (.w4 85788575739123206 22589043448810738 261569115455687946 233560542946990034) (.w4 55810503802953390 212022364130576210 112945246859756826 210901549652446330)) (.seq (.w4 104503767894004490 10063028926873890 125331765019091714 80434083863366779) (.w4 202597655574288934 43841069876057730 198374723450509194 77758654278831211)))) (.seq (.seq (.seq (.w4 312790689479986134 209775623940413278 224097356585307190 39057893680547230) (.w4 115764673765246682 105625565986360374 111965530554700554 229757452481271618)) (.seq (.w4 119102633389791094 38634328446405074 57491266188412334 108022548714954670) (.w4 106611037838713354 279296751943358614 275783692152281186 198097560474421362))) (.seq (.seq (.w4 10347394507544066 55804426334183482 62419045382162530 72692778939122898) (.w4 209494075797603570 114774679697954634 43983503995640142 171495052882019550)) (.seq (.w4 45954202494506502 10203770817678446 112381412322910978 228882925157288466) (.seq (.w4 227785615681062566 106896545773849146 207237783604759474 198372653344528747) (.w4 17381648085652990 214140387687760426 52391096915138494 71707315889833474)))))) (.seq (.seq (.seq (.seq (.w4 73114669453215934 18937853189885186 285207717755289758 13018941435610938) (.w4 106755808143546698 209494075805338546 211324350406530890 99578170577458694)) (.seq (.w4 228916910114936638 45952802200292302 70726774883420466 78891614154493038) (.w4 108159571099191718 242006693897276230 43417822345104602 61152408003216590))) (.seq (.seq (.w4 227081292564989970 99578170577460742 111958074397628222 212022364130574618) (.w4 290277123648984926 125327045048467734 164876735819352370 107597067874009382)) (.seq (.w4 116743368196394203 115757273535947450 209635419047267646 55805452926392126) (.seq (.w4 210479384244454626 104500843021275914 9790113887881746 125330163016074522) (.w4 303791491498705178 77508265873998 199924411909475350 111256259557788202))))) (.seq (.seq (.seq (.w4 315190721323278642 55810353421157602 210475235497150006 108163204584117754) (.w4 201467116985587330 89617943828436582 107736250380132657 31316425696680870)) (.seq (.w4 285205132184980538 109846006967895770 210474994811079734 171629674148599426) (.w4 312792415981475702 9925409787808242 112382073474585166 303791491498708458))) (.seq (.seq (.w4 36944211351604275 281411143041354838 31315270366596078 106612008508522498) (.w4 226661120239143914 58062157720520222 211746008765893230 290273597518973458)) (.seq (.w4 201753337845842198 171635631450166882 312792415981475702 9925409787808242) (.seq (.w4 112382073474585166 303791491498708458 77508155903026 111256259487532138) (.w4 315190721426038714 87899686378081270 89588957005284578 83466078))))))))
def a7 : List (Nat × Nat) := [(1727,1477479867622828387741463137880695139713060076162186936336),(1483,1361806889702377171271013498953),(438,980882457750562675709640873034387368338292282522723287051),(1548,650688677645415766879081006602953402990622),(632,8377231915976550547725102250860682),(890,72845344526514489429401665),(798,72845381613666766674272321),(794,40213934036205792767338206224622649417),(1626,27119703448029667666692041046210513039318542815886103639326793),(2016,1243033631207915541),(1560,6247427835986115671243904457670676),(364,1846978502571672850920479263036054528633332760368199965860217710706750),(1921,50059241303272948234720572569280899937421373988992),(1619,72845344526515039185215553),(636,135521031536352489378333654420282762835015391939627219041145465849515343171696350358931563042217868410896)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 211182650922961393 10347394596146178 112382301141011378 201470746417758490) (.w4 227927710509635174 89618420672299298 355243216935685 285770839537682610)) (.seq (.w4 226661012814763570 315183368534297690 55810353420371170 89582660712859178) (.w4 227930519414836270 125330163182144622 198234793416004174 202741622762968946))) (.seq (.seq (.w4 9781558245395354 156681041833165094 166281422094409978 148130860106056038) (.w4 157986504620839118 104506855836943922 198375938994408350 45671855453834882)) (.seq (.w4 53132965266394298 9926131139153862 152530689167139586 156997351995148273) (.w4 202169481670238742 9785591307638394 198375938994405734 310787384599187610)))) (.seq (.seq (.seq (.w4 151337470940613130 69033827677834730 72551569246981050 246507764770479506) (.w4 106894776043899106 142083980075931390 114630987186897174 210901167465627938)) (.seq (.w4 262832079635321422 101269141110359342 157000465846437242 16118267275972722) (.w4 156714623059824846 212872973963305602 43982679241203090 197950539448914158))) (.seq (.seq (.w4 104503767992177418 104644655714342490 142080548447919998 83246531574038806) (.w4 114630987186898194 210899689996878114 39626447525483086 108019198726053874)) (.seq (.w4 67068936039500758 79730443648309318 55664041087272554 49329823297373394) (.seq (.w4 46659298536654218 109009308802811802 107600254630693854 207379878387715034) (.w4 104644642824984178 45671855453573062 10206966165868302 152493778076508930)))))) (.seq (.seq (.seq (.seq (.w4 149539635330752382 218747914735261546 149539751239025098 252274427416778602) (.w4 49329823296325902 90432681900574078 154325328359002470 104506855975096558)) (.seq (.w4 45671855453573062 10206966165868302 152530689167139586 23296764043923813) (.w4 197951840916537978 9926131139546298 210904749183799238 78747307462201934))) (.seq (.seq (.w4 22589090860565590 92403642389306850 156432336104659514 204709220333460510) (.w4 266352193115195654 88878586572638490 97886009320080766 47219723077487174)) (.seq (.w4 43700340943032526 66078271608390866 232012834163459918 45673878458533798) (.seq (.w4 135604905921546558 106896558610386106 107599863763768826 10206657107659778) (.w4 10063046106611994 202316305129480962 114670900384962302 153758018940509205))))) (.seq (.seq (.seq (.w4 2608718324371702 204984536311074938 10063028927138714 198375938994408350) (.w4 72698567562986770 226659505301686934 39059194993641634 129834922317513406)) (.seq (.w4 10344503991668362 53129830128615710 273914334441054886 75367916692506858) (.w4 57914801496328458 53129830141860970 285312559169348262 228768789491813374))) (.seq (.seq (.w4 106611020538905134 303785126532290046 9781558245395354 104647945475784998) (.w4 83815441764946510 57916309029855570 201331159908813066 53130929640249098)) (.seq (.w4 12878466065664591 166281705418981378 19640599899869366 148553051202326622) (.seq (.w4 198231975785729674 10206657201903474 104647945475784982 82830065850326910) (.w4 114640208398976274 310928293878501966 311282472986681998 153616512653003341))))))) (.seq (.seq (.seq (.seq (.seq (.w4 151648635897971798 210899122905616770 10344503903587226 202601138871140638) (.w4 69034961595605634 68473819745821326 130994915691143822 43419819645409365)) (.seq (.w4 70441279798707426 75788668703017126 166290712094379950 210479169457688538) (.w4 202457042612196106 140526689333349278 198375938994405734 26920355730493346))) (.seq (.seq (.w4 20055463629881354 24700960493605494 312233851137885710 142640204044503162) (.w4 68473076740984750 106755425887389610 9925182130954682 212449558904242470)) (.seq (.w4 140809250923153714 164874266230459994 84763442254250270 85499654206720414) (.w4 85083510643821542 49470732583634130 141236325422403546 202596848101163466)))) (.seq (.seq (.seq (.w4 211325995369567834 140809251014252038 141265561035935322 135039675313096057) (.w4 202316309362579706 214133413750149031 294079655650596950 85781829408332854)) (.seq (.w4 140952904720386570 210476910422855578 171495091523619806 202600885275137542) (.w4 9922304411506306 201334599975895318 82830495303800574 58023027157830842))) (.seq (.seq (.w4 257762451599592110 152913503790762174 166290712043917534 104503840726126898) (.w4 130112106616523678 283656792317165854 154921336714762102 12174598049432317)) (.seq (.w4 26989671279690298 54573304061167117 5708520754315793 70375203078686) (.seq (.w4 26951591955989166 151931193193202234 90426454286861838 147567858742268206) (.w4 197950500809017242 10344508286640570 45671842657015418 46799761110404722)))))) (.seq (.seq (.seq (.seq (.w4 9786287116849078 61964183702151938 81565073434942562 43700315183581338) (.w4 147570195106301306 171495052806524854 104503767808677382 164880111852650774)) (.seq (.w4 39023466294089622 43700756571456174 212445891093399126 83816967736823907) (.w4 72410771427887198 134758462302914558 144327048201700094 50597500170604314))) (.seq (.seq (.w4 134197303414820602 303785092052223898 10347394596148862 207101392613611270) (.w4 211325995369568010 134478795637462534 133490935791029834 9922291582832266)) (.seq (.w4 261670778462610178 43700499891953190 202594417034600762 82297674469545878) (.seq (.w4 43986991367915093 71988550358736162 50597500101008490 141512367153155830) (.w4 202457046819213030 255966798844335870 252278637367990877 49329823296326002))))) (.seq (.seq (.seq (.w4 90431646886724990 16118846928654102 202600885334120286 104644466552542850) (.w4 212449292625583998 10066658290239794 150802729307800882 114634809590615762)) (.seq (.w4 164877964172656930 134584629096153370 46799817070027402 9925989522018002) (.w4 82829043744964886 95492573183184058 44545006561462290 43420085744633818))) (.seq (.seq (.w4 50176185420420814 50599664713404582 148833134507262538 129834827822859994) (.w4 171495052706650186 9781558245395354 201331146822189350 104644655710017134)) (.seq (.w4 106333226405666686 20621351350997159 37367051059397766 287465659372209082) (.seq (.w4 198234797780173482 12740000625530734 247206640693906458 228769811708183114) (.w4 211657210 0 0 0))))))))
def a8 : List (Nat × Nat) := [(1171,8892253970518566838337),(2208,5132046378787156242258629502312524),(814,8892258497757694206017),(578,21559457556821979796283144719923996753046796714014),(2211,512569140612277690276099891345),(1001,328066765838537491362954041085864051982352),(191,27916384240671393812694981631319318569),(387,8356979220861965137906916264083484),(1005,316934715351612293156289503273),(1048,347123243000174794697394698944348540747806),(584,347128061451696653219092165510454720995344),(930,4888568321885319814183726875115578),(1065,88045140847973356536299789971512892910286487431242879085763223585),(598,4417549073343682729751234601344499506184172318849372206452700247668949003),(1614,35272588921802538257818177165518129633320737364092852043645806137845702427363933416218894572907069456)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106755434563443001 227257107044568090 38352127466603565 25129520930029582) (.w4 38639374800200482 151788183680122882 211880368330705242 211746008910600046)) (.seq (.w4 9922304411509178 315322649759908118 12741241781160862 211322370583892094) (.w4 57737635250378246 50603405666354386 91834327231570722 23996461312970938))) (.seq (.seq (.w4 54540370230315990 151647403299249186 148552385498644554 105625591755903142) (.w4 202600885371606522 10344503903587226 164880287946309918 45673311515514774)) (.seq (.w4 61964256716588338 81565073434942562 43700315183581338 149962732408341882) (.w4 106755438833637214 201334600063850110 106330670901170766 16121118009298570)))) (.seq (.seq (.seq (.w4 149960091088653238 10206657201898770 164880137622454550 149994974788520242) (.w4 105625574716018417 134478666778878394 164883590491738278 105483239499798847)) (.seq (.w4 265363182360365211 77480095685347898 134478743943584062 202741622784725158) (.w4 207386311974912282 207101388317857394 114633212007225098 284502084977987211))) (.seq (.seq (.w4 26811331471015942 198235733842395138 26846167775775706 258888905583953881) (.w4 114913720533321814 19492750106365090 62277075209096138 226666836865649830)) (.seq (.w4 62559929100606966 78329545558394478 106755640644798886 10347394596020666) (.seq (.w4 202457051202786930 198375938994408350 111537919224518550 112663840548913438) (.w4 9925989500518678 105492370406052430 43700688806381291 298575404096621730)))))) (.seq (.seq (.seq (.seq (.w4 105486168563190930 304740959613813194 86772363585749910 113929370026973826) (.w4 114071172621866614 14006530693831651 114915631929690974 228776451709272618)) (.seq (.w4 69313215172379026 115335125752023978 90433343258298490 106755434436955338) (.w4 10347394596020666 10066134285749150 9784693668251110 12596496990801010))) (.seq (.seq (.w4 113370100823433086 315322654198795914 306458580387661547 39055471315321398) (.w4 269867288680923822 45248869943549550 115337024128222426 104503767992178370)) (.seq (.w4 104644488206024998 212449292625583998 53128709048175802 9925413879614594) (.seq (.w4 164877964180914634 261956784816718114 221735037505571702 273523903578573986) (.w4 10626112051026278 24700621124337666 85781829279751138 299281784502559382))))) (.seq (.seq (.seq (.w4 198229244133967594 104503767992175578 211325995369562406 111537919224518150) (.w4 112663840548913438 9925989500518678 62321145853055566 205408423784024397)) (.seq (.w4 47079071693604710 114069634940865082 202316283649791614 114633212051527434) (.w4 164874266230459522 99538490529743138 298160871034653358 94648720515336326))) (.seq (.seq (.w4 84234893728746334 106187047016139938 105625570430356626 111537880651598810) (.w4 283665180250931882 114950537107150710 67068592319962485 47085144605396162)) (.seq (.w4 62278703082572346 210899122873109634 10206657107796410 10063046106611994) (.seq (.w4 201331147005960962 164880300730422902 153583781815322930 72741724693014) (.w4 130820020238883862 197956801751224706 10206657107665338 104638629691982102))))))) (.seq (.seq (.seq (.seq (.seq (.w4 24984153402970702 114632112635708118 85787232291950979 130116530442537482) (.w4 197947988210028930 315322649759517594 45672813299307086 70731954819459)) (.seq (.w4 150380379341656198 129834827981724694 202600885321273482 10344503903849370) (.w4 82829043548750110 130957012474465234 157735038368686850 290413140858182901))) (.seq (.seq (.w4 45674127694562686 315322641169845146 212448270419826266 114632112464006098) (.w4 83816967736824195 72410771427887198 50597500101003262 202457046912798458)) (.seq (.w4 207556736461379326 307022926166826009 69313215173564170 135886157728386842) (.w4 134478597892801158 303783296838471426 10206657107793534 104638629691982106)))) (.seq (.seq (.seq (.w4 114633212051526222 130957012474465234 253399511156761346 142641750237055366) (.w4 129268093892625682 54504890685263570 90426454093405218 150100493563531394)) (.seq (.w4 150132405066072694 310828241416687829 85787232291950807 130116530442537482) (.w4 82824722735370454 68478285472564498 150101159296962686 68478281177598258))) (.seq (.seq (.w4 157700983655304946 197951574530134186 10063028926876570 114633212007228162) (.w4 296610945177849482 55522298553763942 113788877130368570 23292748066262218)) (.seq (.w4 112100847700214394 130959482188532886 202597668403615582 10063028926873890) (.seq (.w4 202457051202134786 130994915735441998 133496197192949353 213711304184628466) (.w4 232012834163459930 202597668403615582 212449412876015194 81247796564920626)))))) (.seq (.seq (.seq (.seq (.w4 252278637364840830 65656059140310258 198374723438843742 61680226315081342) (.w4 68753731353117242 113788280178155874 252838379000498302 232009170538013022)) (.seq (.w4 82828008462289426 104646979205535638 10067762159752822 104497896498200854) (.w4 211323379821781762 205970909008339386 217940511240560414 141516644862068898))) (.seq (.seq (.w4 171491891652923818 210899170109363718 78327620343272954 226945537456937250) (.w4 242705099622652842 50881701451762582 48488383376328142 205695881608892842)) (.seq (.w4 280285204389500550 295479699031264146 43419123664488650 43559586307704014) (.seq (.w4 44122553444933046 106898602936965002 242707852584884062 210899170162573770) (.w4 42298595691566586 52007683924236414 103373152027609266 48490612650614518))))) (.seq (.seq (.seq (.w4 10066774173751602 106752668604629286 279718938625909178 91270032959932846) (.w4 79173854524672586 43278102715761910 267613689211324874 212022372720773462)) (.seq (.w4 210476176121859606 16117661720711946 198374221012861286 197956900396406646) (.w4 53130195100178282 199917617271571795 169660350317928906 78328923008474710))) (.seq (.seq (.w4 53129864584303322 211182650835797638 55807342752244154 106899139730671218) (.w4 126881316162177226 210479350137558522 169484584046760714 242705133750918930)) (.seq (.w4 79876653127769818 126881316161127642 106896545725879802 248586130608558858) (.seq (.w4 145452492738339402 161505538589656402 315330883398997498 281969351331972435) (.w4 171497646885766770 211392006 0 0))))))))
def a9 : List (Nat × Nat) := [(1614,116701132483555248578132435991333898093590426503723678217628905723720131346448),(550,234141852234953077116370830957855493169185),(492,10425475487314616722561843601989666),(1648,328066599644497958748720446518017002799120),(470,8701738092350315429607991554441289),(2240,1085480216648294465),(1988,62267206711389540638597185),(340,2687520220167476318913212905845814238336483375),(1612,2687520222992653779327504140455108411795251230)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 226980807568202033 285346200385815417 91977130541384526 211464125899803646) (.w4 155031614210512766 9787296508617474 226383854452508003 220648604140904542)) (.seq (.w4 280286320933935257 44686568668728286 212022346950182362 198374723450506774) (.w4 197953713503670842 69736046257014103 214562313326105298 169804880019134414))) (.seq (.seq (.w4 106609405513501642 101545355605377758 44545633690256610 43701427776324846) (.w4 210476785945871574 68474842000985054 48103472838283834 280285204386618689)) (.seq (.w4 79166157942754270 43559586307704054 210901167290128266 263572185233561438) (.w4 73113926234608269 263537494671428554 48062361375147258 52711117963464374)))) (.seq (.seq (.seq (.w4 84098816212927698 242710279122781418 88177046597736574 91274731608016114) (.w4 279724775431015022 171495065753816598 48100298869118470 169804953084042525)) (.seq (.w4 26107592239546958 95915018788735962 44546105901778130 43701427776324846) (.w4 44264506579944662 197951149482247398 210476176121861994 263573538173293322))) (.seq (.seq (.w4 47787040998098801 205975591502944494 106896545790498722 126878026360361738) (.w4 280320328624575034 249882651216777937 106755425985430250 60449025500416671)) (.seq (.w4 169802844315525674 95634376798306994 214560638415476506 159112284211189710) (.seq (.w4 161497734864503258 101543745031308850 43420442219448522 79876652934956238) (.w4 84098816213189850 242710279122781418 68475520657460118 44404037015376442)))))) (.seq (.seq (.seq (.seq (.w4 43983332086716298 197951149545300174 210478967751513962 64112610033503198) (.w4 211320600991439794 212022355540379870 64147164234061662 95632968048513677)) (.seq (.w4 207664505781297250 16682247890343838 48626604088958274 48490797144409434) (.w4 68475713728750154 161505538619281978 91271128152088334 95914503407338722))) (.seq (.seq (.w4 44546105901778130 43701427776324846 44264506579944662 197951149482247398) (.w4 210476176121861994 279863902450422538 47642110532887298 10066774175850102)) (.seq (.w4 278873723483529790 53136740750662526 242711069618275974 53974529883184858) (.w4 106899139730671218 84091970035189210 126881316161651946 171495052880975354)))) (.seq (.seq (.seq (.w4 278916140683040262 24566330356736617 303790379101782106 198374221012863890) (.w4 210900304144177014 252667487705703170 169800946050728642 37087452865434322)) (.seq (.w4 198234797708745590 211746008910731118 197953713538272258 280280179145613251) (.w4 38922645249005230 31595572578550826 7679519664440190 9218492343984022))) (.seq (.seq (.w4 48491703543201794 68475713816822038 22734157658133050 79877065228747414) (.w4 43701406127294922 43559616338527474 93945058803778798 289428347820246526)) (.seq (.w4 161497610262486798 295482228859409058 106896558610390746 198374723451295226) (.seq (.w4 44722517641863610 197948099876163993 152073902164447643 74663567746732646) (.w4 206257092061764538 315329749431948794 55802729910307730 43982236835317858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44404036998333662 212022372720773462 53134455770257246 284501680966665090) (.w4 18055878512806886 285767854720223570 108023845779611682 228773625794337266)) (.seq (.w4 10766759322517958 492583403978862 77758314892954502 275361578498852450) (.w4 275218349774014882 211323774989311790 315329749614136282 83111970224016254))) (.seq (.seq (.w4 105623792110472090 43982434407614758 43559586280834270 44404036990213810) (.w4 171491848834979722 44685580693739014 106193415369754086 131105717152186370)) (.seq (.w4 242705056585814118 212022346950182362 131138208691197790 131946431229396429) (.w4 48347328143885054 205696152191830122 206679480799794898 303787909586026802)))) (.seq (.seq (.seq (.w4 44687333072511746 105623792110472090 43841069851936682 43278102740534746) (.w4 198374723450509194 50600234863658470 24145994806660802 53128730518422206)) (.seq (.w4 44693775611397426 43982236794424218 171495052882019550 69737574047520262) (.w4 144187869706651670 74777539187318 129412482348945334 70728617349943226))) (.seq (.seq (.w4 212022346950182570 198374723438843742 44693775653085626 69034961420615974) (.w4 99997041548230963 72136525006576294 276480980057393150 61012611110082450)) (.seq (.w4 44263299518892282 57915252481524954 141515390756914790 204565686798845234) (.seq (.w4 210479070858778218 171494670532024170 212590459639895558 77764378344262582) (.w4 141513316365043102 131242524738127334 212021354813132778 210476137272641222)))))) (.seq (.seq (.seq (.seq (.w4 315328396576232954 10347394448951610 85646008357847326 51587185298180970) (.w4 91832965718410686 281125781093554102 291544439682832154 242705099566423854)) (.seq (.w4 291574513048295318 155871516469566213 27522925674962838 228769592628019970) (.w4 303785126447879674 10347394701007602 249746821761433886 106188026296600142))) (.seq (.seq (.w4 13448416710559166 273248201124943654 262411332914583254 291544014372804498) (.w4 106752668519569990 212587156877679346 75507365466538278 93944788259900270)) (.seq (.w4 79307183238481522 88173357197494950 44404037022058434 103515611742143854) (.seq (.w4 212022364130575746 83111540789942110 213852358475220214 132086180900577698) (.w4 14010146830484034 10626112228101114 105060919456897394 130260463514623954))))) (.seq (.seq (.seq (.w4 198234793319533206 242711069455095670 16114749603914498 43418891748706926) (.w4 46796707428762830 224268338149133210 43841069846167858 198374723450509194)) (.seq (.w4 132898368849119546 57641517137462686 229194253247382190 315328383575197158) (.w4 58054521134056694 210479384244454626 224518473911571210 205975591509099850))) (.seq (.seq (.w4 106898452692672454 53974529835866866 52707527312345710 212022346950183118) (.w4 221632413703673694 75788668700133329 141518435950858242 236653237273038814)) (.seq (.w4 83108646028641650 43841069846168010 43278102732539562 129413354156398474) (.seq (.w4 211323392791478630 141661028730601874 144157136173733370 73115347979276918) (.w4 144509197660655626 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1612,40047172054535002682926752156841746462),(1567,675201973269600871836279783071728327295138),(679,3089750485287200914279329039061520609799759069184604241945),(455,585321232131540824782734494310345403342894),(317,40047171975299283718130442293565988922),(433,10446366346659279936805053477829917311109623952285576542412830),(76,1477465647577261417015696999366935435185840134880638541854),(677,6653913739470286944589365669341230125942604824053796170503483877576941598),(1628,99151041177276971947221228775176638100229151752396514230626689054),(1574,3658064823184383189491547377607584088945740444371053464570183743526742821006148354072),(1026,116704887289714961750026172496096151172980408640326144260726143684744841461776)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 11899080290930697 141656231518994434 303785126532028786 104219269369240306) (.w4 10063046194824438 212274312254914866 79448229936439402 49470749763503346)) (.seq (.w4 46798421112986182 204565686794913478 197950539414444402 103522045744321290) (.w4 104500804223437114 229226512733110566 160795833930815785 157837589391018646))) (.seq (.seq (.w4 43981979141085766 212022454333408478 229194798818725522 104497900793299250) (.w4 198374723438843742 44686688827417346 167408786563170611 106609384227152542)) (.seq (.w4 197956702900126438 16124065573833690 273249020409382374 197956793128260326) (.w4 43982236837026546 171495052882019550 275883572506203654 167416873933932602)))) (.seq (.seq (.seq (.w4 77762326511948518 42857475143829682 106893457487758534 212030649364452858) (.w4 167448480686872414 106609272637297073 229198294812918494 106755425944937034)) (.seq (.w4 58054706014003642 210479384244454626 231131250373628682 75796137719045562) (.w4 309134293468251330 11893273481777782 286621522204889138 106895231401398238))) (.seq (.seq (.w4 242711069456406010 93942765328343810 210479384244454626 286581820785627914) (.w4 311804861226614786 26114099191161426 303785126532031050 58054706014001906)) (.seq (.w4 210479384244454626 170191209246167818 248193470809442482 144188891901920450) (.seq (.w4 315325643526835166 55803734875769146 210479384244454626 145562148783985418) (.w4 309133228254633218 74820506946098 144189879971554054 43983332157622186)))))) (.seq (.seq (.seq (.seq (.w4 197953700692821214 242711069540422410 222405525988254466 79308042344666866) (.w4 217511555672638682 91833863501455414 122803085802802722 201753342288530874)) (.seq (.w4 106896558610387606 303787922531096058 50705790194754306 103795390310188282) (.w4 57494487381248162 24702708645430874 211605267218498414 303785152302224138))) (.seq (.seq (.w4 124484844826332030 197956900379493682 161920870590881847 51026193643668674) (.w4 43981798744589938 43841056939901818 286618365453336578 167411793032450026)) (.seq (.w4 198374723438843742 44693775653085626 76358257690247474 42863565443897770) (.w4 43989899094199330 145875744591776306 286621522402279426 58762275944467874)))) (.seq (.seq (.seq (.w4 106896545539494550 108162813717190138 83115109974090170 53270892772951286) (.w4 72833241758501282 166708595148129682 236654929376907894 242702114358234798)) (.seq (.w4 16118292932266878 197951699095323954 205831597204022018 231169465817700054) (.w4 42863565464737682 168261101309987874 88174602746143494 93944045200279758))) (.seq (.seq (.w4 11893273442454286 43981790149936362 43278132772536322 161080526057833694) (.w4 210473242517901590 198374723438840798 315329749614136322 44686688928995222)) (.seq (.w4 106758810247528755 267756033237485019 242705060767538850 198374723450509194) (.seq (.w4 75789265700947403 307023905506792038 159244831190619866 261279149476879670) (.w4 155588096109912254 79307166132146910 43420382104192986 212022364129920226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171494670532024158 83112893645657606 101262917612306890 77901088239852974) (.w4 307023905468386806 16120483387739586 167445375453828710 74667716723148565)) (.seq (.w4 43700950856960210 261286721393853650 26532257263716266 12596007366361846) (.w4 310540070593301178 201753350878466830 165722277454614046 109283963270530242))) (.seq (.seq (.w4 210478967606805978 106755833995267038 83115110030969858 24558990316471542) (.w4 91837942498820402 285768378591416826 26116130640169914 106752668617086842)) (.seq (.w4 71324399239446 242711069494550482 43841069884967534 212022381310970314) (.w4 210482536893976018 161747011484455690 145877741762315722 315328383591058898)))) (.seq (.seq (.seq (.w4 10767167372593466 266770647467984663 294920537384753578 93944693773371734) (.w4 91834546233871118 43981790149936362 44404024205051354 315463571963053262)) (.seq (.w4 126175855007307658 10766716382283542 171494670532024158 242711069456406022) (.w4 83111974619783938 307023689538962678 98415794559193746 236655191317875398))) (.seq (.seq (.w4 103793912741691742 284502587276854042 86773064868239130 272404536407690214) (.w4 242705060740007398 49612501021297534 43982236877784626 43278102740534494)) (.seq (.w4 212022355540379050 167307743198517086 145594097888199709 73493367686218) (.seq (.w4 141656729735202250 198234797699306130 145635522943981438 70440880393488349) (.w4 104781433117808938 123928727978708478 201753338000250758 125752693392479842)))))) (.seq (.seq (.seq (.seq (.w4 44263556166817274 73395968170722770 301356387936442950 304770915912321202) (.w4 104779423005344662 125752598758754342 201891700288851486 145599080137168482)) (.seq (.w4 9781562554122962 315331613531376538 23292546195720506 89729534427103878) (.w4 286620465828794694 242705099535488862 145628956006747110 127299710432649589))) (.seq (.seq (.w4 310541148852784546 145599088727231930 304352457168191490 315331613531374278) (.w4 16115806165863294 125995999890571926 123924467646400538 71394200920593914)) (.seq (.w4 73538221801670858 70731824831746 94655424993763962 127300934510906042) (.seq (.w4 201471875829665270 42714143435985510 23292747983293474 83115110030972410) (.w4 25016417219314934 23015396380442949 131239136123755078 10063505682796522))))) (.seq (.seq (.seq (.w4 198235218519064854 106470446215403394 286611897194185006 49617371599278222) (.w4 124488778859349218 171495052978230778 50174590865479174 190212511800690318)) (.seq (.w4 187679185416426762 185568054369653958 184724368172323986 190916010211218550) (.w4 191619663294043222 192323320671573046 193589932297884702 194575077537420298))) (.seq (.seq (.w4 195137984542086126 215122682119263182 188664502460027838 208222744142615526) (.w4 275218349867734810 13166009906569306 40326184757562358 23019300377134206)) (.seq (.w4 250310949590076442 211604863388158942 195278953877411714 211042347218176914) (.seq (.w4 187539148029891942 106471129215732026 31314415698646006 242711069622599682) (.w4 43983250457429554 43278102745384158 167483274 0))))))))
def a11 : List (Nat × Nat) := [(677,18910452367624479478281858471960745131195698741321),(374,2596430708915515524025508912562208),(370,42540427827315870186298817508161847369),(76,328060783399833167261006729680911805661231),(521,328066765311209696948297589708200040579096),(177,2687494356215084999014206969668603211208319021),(1188,180356520296321558690599820431753597457475927303094305),(1277,1463640315863359779450635210867531509817978822922981903170142894456531224215217030274146680836)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176842068120769525 175012424905462678 283380230807688034 172619805996420562) (.w4 171775355295568674 198374723414595410 197951828054710134 161747664290521858)) (.seq (.w4 167269839992325578 315328383554883026 212268080252388598 228457233806858010) (.w4 46803253129844510 9781562665799342 83108646048304026 43841069846171138))) (.seq (.seq (.w4 228523817459844778 168255002619354785 167273478083517386 44264360383940950) (.w4 168115970024998130 43278132772536322 212029772929892998 24984754764583394)) (.seq (.w4 106896545539492818 303787922531096058 212446419389324018 231126469931898778) (.w4 232430773138694582 106615628107580722 107314961502505930 50173325021743046)))) (.seq (.seq (.seq (.w4 158264380311537770 55805594655595830 43841069880378994 79310679322724010) (.w4 53131663922103506 70731853270686 150944974469929542 242707839583855030)) (.seq (.w4 67625877208107902 212022364130577006 25022142471280478 235390297793830157) (.w4 302383455395979206 129415213767001398 197950539531358202 43420051533667058))) (.seq (.seq (.w4 87188937814115534 43841069887457574 198374723450509194 233556475425757535) (.w4 24985978941411874 158259307818582354 150944974469929542 10069703340401078)) (.seq (.w4 107599850816471318 103522045785612730 44686688928861074 67626066155471154) (.seq (.w4 212022364130577006 25022142471280478 150949526968669745 46797008309788306) (.w4 242708243451811322 43982236872542082 171495052882019550 107741600906843654)))))) (.seq (.seq (.seq (.seq (.w4 141656673819892174 242708243451811322 212022364130577006 172937242732730206) (.w4 37367051076568197 33574719296569898 26252564694892546 78322785506104882)) (.seq (.w4 303646399044586454 308848433258631986 197950603863859658 211183041765250558) (.w4 315329749614136282 43841069887457154 198374723450509194 73704019366699))) (.seq (.seq (.w4 150945975197304266 247243763317544442 89723105982618489 303647610300076078) (.w4 106895390413494734 315329749614138874 43983332094445442 43278102740534494)) (.seq (.w4 198374723450509194 158259935021273899 105625591787356894 164595295303180478) (.w4 231162267585413966 199917604456563578 211182650922966994 106752668617086842)))) (.seq (.seq (.seq (.w4 83115109974084610 43841069884967534 212022381310970314 308854472111888222) (.w4 303791156482212770 208509437567472443 212309555953342130 92114775673872786)) (.seq (.w4 42859850302036430 107599850818702362 212452861772631002 82404460227266874) (.w4 79306912611502702 210479384243930322 173638061161386762 230745891807364461))) (.seq (.seq (.w4 261704561689043094 204423141222848762 46945180301466026 247212491520411546) (.w4 24986172057654086 303785169397550046 212446397914487538 10767781588703130)) (.seq (.w4 67625877171274970 43983332078455214 43278102740534494 212022381310969546) (.seq (.w4 25022142471280478 143342435421590329 149120596932497914 242707839563534790) (.w4 67624691761357570 212022364130577006 25022142471280478 131667047934394749))))))) (.seq (.seq (.seq (.seq (.seq (.w4 303649444188983842 9781562743653862 303785152301829018 212446419389324018) (.w4 43983332064691762 171495052882019550 109292015433258502 261707722840283730)) (.seq (.w4 212309555858184426 68470220738077110 228494856671398458 107597071897002630) (.w4 242711069456403418 67626899530785538 93944788261735182 43419935412520162))) (.seq (.seq (.w4 171495052882019534 30859356227048966 42714736110535546 286616836528996354) (.w4 160093443803652534 67627230068672942 210479384244454626 171495087241238010)) (.seq (.w4 242711069455881734 25016417161782018 79449170693789585 57915239582991570) (.w4 122795840360450479 201612609001947414 58760283158782355 42717711652850582)))) (.seq (.seq (.seq (.w4 66920690818163146 43986566175064994 218497379575990030 211182650838161298) (.w4 123644126481162682 85679987201478118 172652043949639757 24418896975037305)) (.seq (.w4 78184942677198018 222443586937362666 75367392549472682 93804394330260690) (.w4 228489926024960462 68470220537667986 123641704009501242 201612613390112454))) (.seq (.seq (.w4 197950539422701158 315325626359682938 44686688928995222 243410615398531378) (.w4 302522414709279222 48910698995451130 104497883613692190 83108645922474974)) (.seq (.w4 43278102710388634 242710545369727866 232430476785157506 212022364130577006) (.seq (.w4 198374723450506754 197951974018850746 168079781946794754 109283967746247158) (.w4 107743268390248942 93945058845595774 71710962942842 92114775670981870)))))) (.seq (.seq (.seq (.seq (.w4 153901445203435474 83105815462088194 171494670628488438 242711069456406022) (.w4 44833798918742786 228634387155322794 10065094920312798 105483471239316954)) (.seq (.w4 279724298874724794 62422004581338078 61153129527706834 126881316161914098) (.w4 210479350137558522 262229455001555722 305757366898068318 230183466051772310))) (.seq (.seq (.w4 104076328304968842 167133453266001822 78467646163587802 264522794579724482) (.w4 104497883866662190 211183041765250558 22315428412465594 211322069941551466)) (.seq (.w4 295479699033360258 43278102756001998 266347051816126922 267613663440734430) (.seq (.w4 212022372720773462 210476176121859606 68476194940719882 315328778852962874) (.w4 46656884965283923 211320600977933958 71578010557791 23855234324439754))))) (.seq (.seq (.seq (.w4 32727567290011686 315894580638449678 10771428002306130 22308663638433258) (.w4 279857838032363554 295482228859408878 197950539595847518 171495078651041282)) (.seq (.w4 104225733284271622 280813159872924622 239333434159991782 286611897212279142) (.w4 143060037032812578 211323762073862778 315329749614136282 9784444476001230))) (.seq (.seq (.w4 280814160568058150 20058379904814054 106333595633523346 198378322449203874) (.w4 11901687266350966 242711069622599682 160335796730536706 20058341254044990)) (.seq (.w4 106334579270556982 43419935527470762 171495052882019534 9784444553467398) (.seq (.w4 251853740607734054 315322649934629778 143342560186896847 10070416383611342) (.w4 315328383628935446 83106850622999422 149395538 0))))))))
def a12 : List (Nat × Nat) := [(1188,248506071220424),(2157,45311345746909052920052943643921819541116678127662),(1228,3947559966739544484364774664973158201067683870),(1756,18910452363538931079730014851644525875902569365536),(1230,1477480612897196898289613920310560963565031926255069691935),(619,1027563078209849254113373970577),(2148,68791747745793412086074416798265516065),(1623,8397430139611794846516345281101969),(1226,8965456470705642566969185942061114),(317,4888486614820855368092756415619130),(76,40047171975299283275192398547746512943),(1879,563549972942051925831351789325523352690761),(1556,4888570797766025844498345006538817),(1789,180356520129052355747270194912608749153680716577603600),(142,812253556344859151696181276496013697484634614930804501474343875969040),(1139,4460477100489524461474708663709778735851233313)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 43841069846172109 198374723450509194 107180932786196943 210479968580736790) (.w4 12455948493851598 211323392791478730 286611897215156626 15699280153190899)) (.seq (.w4 313782199600221178 26538347471772954 70800413230034 210901180326420434) (.w4 106755834007590402 12455948493851574 12033408800227786 91839184758837350))) (.seq (.seq (.w4 197529821727629202 42863896204482038 52709524470957254 211880969482863050) (.w4 303785169494545914 83108732015287026 93943637151389778 210479384244454626)) (.seq (.w4 12495346391520010 109151532309225561 109010768971768314 23717486148787146) (.w4 197951828159168882 31320540237210370 231164062914085207 91839352537028498)))) (.seq (.seq (.seq (.w4 42715135684186614 286611897194318882 84095543419146382 93945058837334474) (.w4 43418874555992846 43278132772537570 106896545726923998 108162813717190138)) (.seq (.w4 104225733227389370 83111974619776246 101263480248047698 222579453919823466) (.w4 21187956405504562 7812152715450134 104923085651253314 122800762206490142))) (.seq (.seq (.w4 9781571362297930 106755434478504858 212587221234551810 204565158606473530) (.w4 71324399239626 211322576489881514 123647154229155334 197952171602936442)) (.seq (.w4 212273994453951234 43419939753894078 108158527233918170 228242815096357087) (.seq (.w4 8937502702764305 305894152886092378 26670245841800142 23714651453063170) (.w4 32053192853095034 261138416100382905 122802548918131994 109285462181353814)))))) (.seq (.seq (.seq (.seq (.w4 218786052866641442 124482692870635978 160376610831012622 106896558599111330) (.w4 211323783548573178 44693775709965314 271944907267574074 280848751232353770)) (.seq (.w4 106334476144679338 212022364130577006 31320145075181406 272011808962314242) (.w4 66927408268516641 92114775846625434 106609379874377410 106755425888575026))) (.seq (.seq (.w4 44693775653085626 43422409350256538 93944337255171278 88173374377888290) (.w4 210479384244978930 10347394592084746 132968427283874078 23575270955881001)) (.seq (.w4 293794525822651350 158259814764057122 86909417221725494 197948705572200854) (.w4 83108731818675070 82403863210037710 43841069854034542 43419935527470762)))) (.seq (.seq (.seq (.w4 171495052882019534 10344503991667678 289427033518047518 11893681614951942) (.w4 303788553998499842 257025896072944370 262408197530127354 46943045630763162)) (.seq (.w4 143908031151540122 12736744856817346 197950539668987858 315329749614139254) (.w4 219060437001243518 49611285388136910 212022364130577006 104503639019951966))) (.seq (.seq (.w4 44684833314504982 66923070432644803 220614021157820666 68470220672934042) (.w4 150945279266982458 198374723438840798 43278102744078234 91271128152081794)) (.seq (.w4 61153129528231138 161746921146746098 107737285643803398 293655502059016698) (.seq (.w4 68470220672934294 143345136976071226 286615951632306630 9781571130167262) (.w4 107599850818702234 212593599260991930 43422409476868410 82403863210034382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43841069884967534 212022381310970314 132967796039817054 212309555861986729) (.w4 86913540444593422 106895145523284530 212450645444204026 93944788273272730)) (.seq (.w4 43419935412520162 44404037015373006 212022372720773462 131278946179553118) (.w4 237079031579349733 131240519011213718 242705099535484210 93944788243515706))) (.seq (.seq (.w4 88173374377888290 210479384244978930 267158943585997578 294921886022044150) (.w4 164597511386373534 242705099535485918 93945312364533654 43419935412520162)) (.seq (.w4 44404037015373006 212022372720773462 262446285326718814 169942366415823061) (.w4 208646064737945454 68470220677257342 109283972064807482 71324666895306)))) (.seq (.seq (.seq (.w4 197956110238950162 242711069456406390 212585339909907202 67629257473984826) (.w4 43841069884967534 44404036990208458 198374723450509194 269029064698072770)) (.seq (.w4 259457185597952318 103234119564329346 157982192263696718 106893307178852758) (.w4 83108646048304090 93944788243514754 43418891735467234 171495052882019534))) (.seq (.seq (.w4 197671826107471366 150942388696451642 242565799736219130 208504988019790078) (.w4 29773965553635662 305612398973881326 23863682257847166 493021576499130)) (.seq (.w4 211605267214049866 67627608285449202 44684833428932902 46941980537198070) (.seq (.w4 92115471478626430 197952171681321154 44546106065488186 43841069887456494) (.w4 198374723450509194 89724895972270850 142922254506859090 150943767380957310)))))) (.seq (.seq (.seq (.seq (.w4 315325643526838058 93947167796431162 88173374377888290 210479384244978930) (.w4 161748927039869706 109283967746247158 107735503232377326 68477534991220738)) (.seq (.w4 208648212150946362 93945058845593282 43841082725827826 171494670628493194) (.w4 242711069456406022 160377053174899458 293657795536654019 50034253784096234))) (.seq (.seq (.w4 94506557091677990 107741215489198698 285204522328726162 226661377965230262) (.w4 9781571130166690 303787102228646810 83111974520953586 87190647352661606)) (.seq (.w4 171629755843417782 125187428448409462 124482989406622158 44693775611399874) (.w4 268881709826606799 107315355501038594 66923955013878642 207946427491753230)))) (.seq (.seq (.seq (.w4 99295402801043186 208646189123176658 67345351418251706 248194436963043106) (.w4 250305503644681414 285204522328728286 127304022621225638 46936633175909138)) (.seq (.w4 87187262816454554 123643121349365202 83110381112858294 104217473878267986) (.w4 197950539595453958 107600267527919478 315329749614136322 267198207172314359))) (.seq (.seq (.w4 96619539288760142 169807701925894330 309275752509806134 10775633005314506) (.w4 99581198543162330 14434609881221958 44122553444925894 43559586307710354)) (.seq (.w4 106896545647630218 32727567055655690 9930533754961934 211185872005697378) (.seq (.w4 155031176174048770 198375530904756994 200348809419134838 72106155376666) (.w4 288730480195866294 231871675766867594 282707853778684074 0))))))))
def a13 : List (Nat × Nat) := [(2172,12153737994736930436873341426414685054175586283461382370508832),(55,1027567612751723581234965217480),(1621,125133231101924256030810257),(227,1054475172166577443165507329795343278454541735239218216971),(1932,57450413472792082440534243820016102806663597766335630170149345913914465271842),(932,23386713718878568244752667940949812645848563654702),(1864,2854823452177758401123249502288358378614366254),(1482,82421912486566668665163440119046602914),(317,596739088723248946300385304641),(76,4888570797766025790428759588347951),(2008,42242935967933493099605181841998209586405004944809973740380199290228126062082235673830974513247802515741837865371720128017992530819188613126)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 103518472243978081 295479699033360258 79872753038592990 126881316161127642) (.w4 289427037951956830 68475237163012406 282712865926615610 29771160738012125)) (.seq (.w4 352807969819630 311672528869987030 211466702831157450 101542804470699902) (.w4 289426698765010146 199917720321595254 279865783461807010 303786599650492698))) (.seq (.seq (.w4 79876653051877234 126881316161127642 198374723354040158 315328778852962874) (.w4 169525698665815907 214704120470505658 91975064869345038 315894653652898518)) (.seq (.w4 68477414682984654 266353863602803258 88174473926873746 43700340975405734) (.w4 44121256326923506 93943594220979414 212029562724360778 279857837781090962)))) (.seq (.seq (.seq (.w4 138559929343218158 210901549682860238 171495078638717918 242711069456406022) (.w4 71952370602025730 77759006424893374 307023905479266114 72698134849855154)) (.seq (.w4 43981824514393802 138135182744420690 16120912828497922 133634177502878710) (.w4 10066860155669878 210476102857851158 303787922531096058 44687311794936562))) (.seq (.seq (.w4 276517199334148410 16123751781179985 166286403165062010 170226856306612222) (.w4 238060264083493602 280847849402081470 108162800772127146 43278102744079090)) (.seq (.w4 43841069887458062 198374723450509194 216138471988040115 96618675986176857) (.seq (.w4 216106654778986346 107737341478379982 43983564114301362 171495052882019550) (.w4 8661804612001826 286611897212272978 138741602246533562 107884285177173905)))))) (.seq (.seq (.seq (.seq (.w4 168120144778304926 197950539528082094 212590459639892994 43841069887458062) (.w4 88173357197494478 44264506372064498 171495052882019558 222721152449353222)) (.seq (.w4 304485566995431874 199926323383042974 210899990480096246 108163204584117754) (.w4 198378322448810442 31314454091863926 137431465236565026 315329749598142466))) (.seq (.seq (.w4 138807213297574662 109283967673901554 315463082309128002 211323392791486418) (.w4 315329749614136322 276479124516439286 232288652610277811 3870768441921466)) (.seq (.w4 308856340263404218 211323379833446858 315331613447752666 196399656871857022) (.w4 231164062914091467 91839352537028498 42715135678550342 159389335389801506)))) (.seq (.seq (.seq (.w4 242705099535485918 212590459455480578 99580210484676922 79306912611502702) (.w4 44546105901778130 44122553444926702 198374723450509194 268882194900095411)) (.seq (.w4 237502674383866834 29770894510721734 108160017771070142 13162243109362418) (.w4 91834327425254119 280842321609822714 27798941747976618 161786425406983146))) (.seq (.seq (.w4 272828947727057770 108160043500640122 43983332081077006 44404037015373022) (.w4 289431878416406410 31314905252173318 197951828156547074 26151611562271162)) (.seq (.w4 212309555751361961 161780545579065534 109283963270402554 84095513469977318) (.seq (.w4 99574639975926218 43981790149936362 43841048366482662 197950539595454346) (.w4 242705099535880970 212590459455480578 159428827407780154 33566129438527005))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122802673628553842 126171907795780514 308857989772148750 211182650838163914) (.w4 201612608982027226 198375938890077878 315466965031911882 197956900528917946)) (.seq (.w4 285773584263971227 499176412741670 71221303247250 310546358360941210) (.w4 171629420757981022 26494630157817718 126030422988096246 106611050574847914))) (.seq (.seq (.w4 222578075265730186 122794886747595378 14428927605801702 12596497100114482) (.w4 171633166241694354 201612694919122294 198377927448532582 106755833995267038)) (.seq (.w4 83106850819613114 96195586450620722 212028338434802910 277467658470622518) (.w4 106896545626784026 315328396576232954 10768954078989182 20337354268581554)))) (.seq (.seq (.seq (.w4 220611027523406778 267478114327529582 164454716744338174 315893760294198858) (.w4 309135169733466574 107739832508555054 285770745301238690 304354145118519310)) (.seq (.w4 107600267527919098 276481332093848538 93944874172617138 88173374377888290) (.w4 79310679298213106 210479384243930322 198378322536633098 31314973799683958))) (.seq (.seq (.w4 303782197446901762 59154210125585138 46940073433433342 42858570505586586) (.w4 106752668521792702 276479124516440958 44693775650197938 43841069855344002)) (.seq (.w4 198374723450509194 153054413278318227 155867500669895218 259458826456731926) (.seq (.w4 49189124477357686 23153406379757310 106899401808744642 242705056501667322) (.w4 276479124516440958 49611328591043226 59464455797540738 43418891735467234)))))) (.seq (.seq (.seq (.seq (.w4 171495052882019534 159389210907055622 107741278846689722 149114180032337458) (.w4 493580012294598 91270952117674442 44404019794872942 197953700692821214)) (.seq (.w4 198374723451164162 10768954331046330 288691779268058802 104357803461640194) (.w4 44968906792174446 222439721412533518 50033996105456006 79166162240473338))) (.seq (.seq (.w4 93804420146595034 199920890209704398 304344833604387746 198232014572558174) (.w4 107600267527919474 83111974518332146 171633067278800566 92116485211887478)) (.seq (.w4 197951097788893082 222443247589956031 135039121360487678 50033996243081106) (.w4 43701406096623826 87615453877570174 127157645801621790 42862139497582106)))) (.seq (.seq (.seq (.w4 231868347147289798 125188807011927350 276483660046735030 210474277497538874) (.w4 106752668604369886 315329749614136322 23298308910582654 75367959462581955)) (.seq (.w4 77759006632642150 154038802498523070 22309255485689790 147846980168353947) (.w4 153201103629652290 38638696318443738 24701544477819218 211325995369565054))) (.seq (.seq (.w4 104498076954990086 106890425437192486 141794447603994234 77482423492608278) (.w4 315323706451236466 81102227436803578 246222012079867114 86907789399105134)) (.seq (.w4 73680836210795174 46797579401102822 9922291665407934 202178672808889242) (.seq (.w4 44688887831662738 73720882596746746 53130792284131657 199921929676327334) (.w4 154037183182873250 308857989658378254 202457321782190538 312125325967692090))))))))
def a14 : List (Nat × Nat) := [(976,85737802188551689080881815652038713376),(1535,47190758146450556230710701714913312779),(185,1739658230460604631281800404876997034680508445),(317,72844127041405624598995009),(1456,1918036971287529295928070886158813550182932491),(2102,344399654349966814663582622706075880079390),(550,28581769071649545546431985650348957729),(523,596739088095789392232052023329),(2217,1477478367208531510657614722651939264960753837865326362656)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 303785062216966821 261253488216970746 99717022404119154 205833251883524706) (.w4 205409617764882134 75226741160221602 76353036164072658 201332383862952218)) (.seq (.w4 104644634235180662 156010308385445782 155730774852964666 101262827341583866) (.w4 257763598359797166 20481979769359994 106894634554954358 106186926926403066))) (.seq (.seq (.w4 62138017086610591 69039711727454846 41165999949843370 29626218412186906) (.w4 141793567394562262 147852598035812982 26670563743565738 22315655785152850)) (.seq (.w4 155728584322253474 109283971860336962 202172659951805094 283656792257140334) (.w4 91831703110358902 149254355110007122 44688888037182366 312130187870672378)))) (.seq (.seq (.seq (.w4 31461423569895673 288732391521588702 52706191559426830 23160944018657090) (.w4 82550180058401099 101684168965294330 311530339847179074 83106915031386290)) (.seq (.w4 200348745274722866 216111628223193018 27936655592194062 311944860125691906) (.w4 23154510338662394 198375938994405426 26538351932514299 70632909510654))) (.seq (.seq (.w4 154037402217815974 155734820647805590 253539291872167106 73685702468510374) (.w4 106752646956909002 210899861599363514 149258160354041726 73717300691272950)) (.seq (.w4 287464164723589521 273246534495437434 147851914950549594 103233600071340370) (.seq (.w4 135045357592579706 104497887908135198 104644651322909114 149258160354041726) (.w4 43419020628526638 204428844974147450 206817001239811986 46938011844020474)))))) (.seq (.seq (.seq (.seq (.w4 67907197565602106 92118856037507298 44688887822880966 91172331152807418) (.w4 154039562613758933 107597140888983786 211325995369570746 155169564303889926)) (.seq (.w4 291441777082439162 154040503234927769 238482966379168682 284505585116973910) (.w4 35255580521857390 35817692934116914 31315051114726322 198097302974300174))) (.seq (.seq (.w4 211464521048856066 303785169397553022 211325995369568006 75366567978276358) (.w4 92114118743886830 83110248078445086 79452791325137870 43701457785654238)) (.seq (.w4 67907197565601662 155165329467842786 202319762581427706 249985709983340146) (.w4 106194485039433902 26674828571906278 23863768157061458 16685022522966650)))) (.seq (.seq (.seq (.w4 155449308493189226 141793764734862530 106758277792603090 202457042707614722) (.w4 198375938994408350 98025960660471954 87329666706770534 205974418839766250)) (.seq (.w4 212308739857259790 80859998614128850 83106919308264666 296184116606994734) (.w4 151084504993830518 197948641168394286 87365577181566826 156017146129486105))) (.seq (.seq (.w4 59182766048216638 229896184070341886 250450347104864690 59323374832785074) (.w4 79448779726587258 43418874557958238 67485680871474394 92114775673872610)) (.seq (.w4 149254642647634118 206816932590854014 198370853677241974 197950539595847518) (.seq (.w4 303785126447880054 287703975392649986 167834632543738630 106470231442261534) (.w4 212310565176940246 43284343294593230 212023038451451690 210481931237393634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171494670532024170 211323392791481330 298858760422721583 272961726809709806) (.w4 49048503012363870 49471939516111078 171494670532024158 103519829457180166)) (.seq (.w4 83111974464325542 247915328670565747 43560217667508106 171491891784648526) (.w4 42292569867261446 303782622450354098 49051745607942426 105484137004205274))) (.seq (.seq (.w4 104497883613431718 197953713673929974 169521425111746607 40885191931530222) (.w4 287737797116494714 13026981838652518 269165499605516962 214837457610412758)) (.seq (.w4 106470231442262142 264240971803203286 169802199996897170 73683640779343090) (.w4 64531134190912750 279724590767867442 126879576699770762 49055143176249550)))) (.seq (.seq (.seq (.w4 64388734584294210 106896558610384142 211605267127408122 303785152302224138) (.w4 44686255232981746 10344503903587226 275602282267738398 275359422431566114)) (.seq (.w4 43420777257698902 43982236872541390 171495052882019550 245376160112809478) (.w4 138134456877253238 307023033519773630 49617186759573966 71710931353938))) (.seq (.seq (.w4 83114233618302174 138560135477270410 210476008485358966 198234793417316202) (.w4 303787922531096450 105345169276082930 9925181983885222 101436851831898390)) (.seq (.w4 13299703407255877 243414168653071126 169664095241438074 106470257211678690) (.seq (.w4 79310675227123030 43420768668422874 43285799404379486 226941212217116274) (.w4 43986935748822318 126879576921412154 106896558610391246 211041913434740218)))))) (.seq (.seq (.seq (.seq (.w4 198374723451295602 295655668148538354 205126570857531789 76919185819768502) (.w4 43560883584702346 295620591127168558 171491891784647950 295656381149156870)) (.seq (.w4 293655862848592297 43981790154656366 83106914991277262 133634177494357898) (.w4 101410382051741538 9922291438911774 106896558610385818 303787922531096058))) (.seq (.seq (.w4 44686255232981746 23715476112968515 76918159231619798 258472843469065170) (.w4 44685542071797382 304344833631262258 197953713673933110 205975363866141114)) (.seq (.w4 200630172991985366 104075580945531050 106468612399374326 95631292995148746) (.w4 59048836153933826 145459046858432634 205975591502684370 212308838657491318)))) (.seq (.seq (.seq (.w4 84090711755526802 15974703582087626 44261980892496190 500146834572530) (.w4 64529459154715878 308850430439917054 212029562724360650 155030884213916898)) (.seq (.w4 210481394523508246 197953743544588138 211323783548573182 303787922531096446) (.w4 101404575239445234 43701921523895186 68894219670325030 218462698982147318))) (.seq (.seq (.w4 106896545744754358 247880570574281458 30864261041948458 310538176441680762) (.w4 43846198105280034 226379052716590306 211605267114956638 303785152302224138)) (.seq (.w4 83112330991569730 64388734555982506 44686255037547790 237780682050609922) (.seq (.w4 22172633519037886 89441094290181074 43422156102503182 43284961850754274) (.w4 212021775943795934 123642206549385518 90007724891120034 86870570))))))))
def a15 : List (Nat × Nat) := [(490,42540346781867654895352041646297743505),(594,1739632369000718639958577188406832220296421387),(2213,42374274412023585695258303086864769150),(2046,221890025490804561286848156776993743167517),(1776,133595712046407637483675805),(317,8892105342385014775873),(457,1341988664296190199478113894473),(720,72843758029936566852919329),(682,4888570794743526773951449556066351),(1552,8634103161024255639625),(1761,1356851500553987354209245298826),(9,40047638445959855320769650333200162863),(662,687704676806123513596982132021585776345137620171762263513905192571389386828861747365270893230556859629600138246767336763251040288800)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 1343674176440921 304354243874587554 198234793319536478 106755438833637234) (.w4 101404575425956866 224271675329677790 43700499904792890 68894219670325030)) (.seq (.w4 302904972952012022 127019463829162510 42861718669692450 88879058978276550) (.w4 43701852819491130 197953700537763622 242705099535880970 105484111238603522))) (.seq (.seq (.w4 273529328286337707 102389845093581738 33849691933706990 169668690940727970) (.w4 73643683546186 24701544766838914 11191849500347394 13160013901660614)) (.seq (.w4 304344833631262258 289432694460850618 197953713673933110 25792858283513350) (.w4 283940801206485430 215824058844520158 39484031674420218 106755430241993370)))) (.seq (.seq (.seq (.w4 155031176152681474 95919047391909738 43278102740538002 43559586307710354) (.w4 278068146534157278 278029672152504309 207664398413273050 279717860593440658)) (.seq (.w4 88173357197494478 84098816213976306 126881316161651946 106898603015214586) (.w4 242707852584884062 106471026199011039 103240308597527254 202879435509270922))) (.seq (.seq (.w4 284509656727494366 27515430961742074 31315051084316678 105484850009020270) (.w4 308854867358719706 493579975330198 211185872108462538 167269217340298754)) (.seq (.w4 212022346950183118 279724775431015182 210478967751511574 96057564458453982) (.seq (.w4 210901167213579074 21186112752689922 292242058243673042 102105058631425774) (.w4 24558908639742478 309138575548814038 86351775656123978 167266906572526298)))))) (.seq (.seq (.seq (.seq (.w4 43418513811379762 304347857298063374 43986935739785250 138559929343221522) (.w4 106896558610391246 211323783548573178 198374723451557754 44693775709965298)) (.seq (.w4 136131049046739778 26248037745886950 315325600577160666 208227455823848010) (.w4 58901806462308127 293088089646630482 106052455733595090 108721344209290290))) (.seq (.seq (.w4 51020477201321814 62426432965117642 108582114114078322 43981790149936346) (.w4 44404007086785706 289287335431832782 250305701308866350 198094055927647606)) (.seq (.w4 108160017693480814 44686255037422322 83111970216414134 207946088123146274) (.w4 211182702378555458 220750081526139358 198238040215716770 29769258283764714)))) (.seq (.seq (.seq (.w4 107600267527914350 37929601368130742 305620138265739270 24701544477819770) (.w4 132754715319274306 19211257760252094 246079947361687546 33006254621791718)) (.seq (.w4 108726910368548010 306598484641126326 44546556912404206 44409830885098706) (.w4 212029596855370958 145734702250005162 210476991933652042 171495070048786310))) (.seq (.seq (.w4 105349416805796826 83108705993426854 13160013901660614 207805350634790946) (.w4 107741215466657558 315325055128639026 493579994729502 310399805664862666)) (.seq (.w4 211459019026923718 42433016411789182 212263752105994 31323417945506578) (.seq (.w4 101402114191327234 20341606262219194 293089068714099434 64535407855211174) (.w4 234399629128436494 210479384465179870 106755438833636858 68894215558990850))))))) (.seq (.seq (.seq (.seq (.seq (.w4 145775521694553878 268037550971618897 207942853920753266 76212676590507802) (.w4 125749562284738627 123925949369877754 52706990415612874 106755438833636858)) (.seq (.w4 105484111238603522 207808172337996362 201894075485329178 22871983016025419) (.w4 60870877187743050 46797540672210146 201612613313957378 316171215216514662))) (.seq (.seq (.w4 29770056960121802 107313290529934318 24701544766832642 211605267114956638) (.w4 96056554922118130 218501305269559882 493579975330806 211185872058524106)) (.seq (.w4 133675052522477058 272826529717227373 71710950623854 210479384470553822) (.w4 242707852584883706 32727567143999554 198235197230350350 86912187498925935)))) (.seq (.seq (.seq (.w4 122795926125217074 93670275386508498 31320999614024298 121249231270119986) (.w4 44686255123664750 107741215350131370 304344833631262258 198235197229828930)) (.seq (.w4 74419025332996574 226377587991448173 170225872754251658 198374723438843742) (.w4 291116179935889091 24567618908131374 30760575312137194 31321729845891810))) (.seq (.seq (.w4 71711016815446 212029772949035526 211605267114956638 242705099451339530) (.w4 15974046665870262 211323392791478646 218499028812367554 493579975330806)) (.seq (.w4 211185872058524106 68893712899184130 125718953308783862 201468963744712650) (.seq (.w4 96625748778391146 23715016377175458 70863247520505162 43418848818693822) (.w4 226383515044088446 121249231101561686 133632515140293346 202879435472181022)))))) (.seq (.seq (.seq (.seq (.w4 106896223507257410 108163204584117754 96054699518796546 493579871914298) (.w4 133674700346827210 352752135897965 284501281560264802 272967267219868670)) (.seq (.w4 211323774977515310 242705082368333690 493068691639222 43841069887463882) (.w4 198374723450509194 76633385688270915 26250782150037730 155311079185646206))) (.seq (.seq (.w4 306605863491016406 91552483063437202 109142676055594738 68894159597800434) (.w4 308851130545014006 197671796304841538 99574704452605422 70721925821827694)) (.seq (.w4 43278102740538002 197951355558369162 315328396576233310 199363419642891230) (.w4 211945936854934 31315051116036098 272820336574532094 102111956401592386)))) (.seq (.seq (.seq (.w4 93951630208600626 212022364307916002 199640256958242178 2745439856825806) (.w4 197953700778803214 198374723451033090 315329749614136322 44686255037418366)) (.seq (.w4 88878260164037442 46797867264151255 9500529944075651 27795905206092642) (.w4 7107245599686902 265786494407221522 70863290470173558 222436934126737182))) (.seq (.seq (.w4 80715455772563522 90565898974994226 127300938951494194 212027269055189774) (.w4 109283963270404614 96056048151760598 197950539595451318 108162813717190518)) (.seq (.w4 68900623650202042 287564805565383926 145455370403253114 22596254819881634) (.seq (.w4 211464121444797394 126878103585232766 308854854388617786 67626066392194834) (.w4 88916141961315554 0 0 0))))))))
def a16 : List (Nat × Nat) := [(987,12103527337029946571646046415144471337901757071090164854702112),(432,343044673494865836623766306118928486596681),(1035,8843734763592567564888348004163613),(528,54510158989907974218757637556390582561701301311316676647863618195981577879562),(1888,1143933674102278848237928702097),(682,72843758029936566852919343),(631,3658077793934310187662229544173488833076131004958348309968147133106662843714032074756)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 210476176047802845 88914088882021122 24840899197997729 69988642977552234) (.w4 165582510581810850 264099070413177418 68894258365402058 303784963399557706)) (.seq (.w4 266350801370417114 267613663440734430 277887517271066966 43419935569417950) (.w4 242708136092959950 44546105961029390 210476785945871598 44685542159487754))) (.seq (.seq (.w4 210901167324862770 247454402540014250 90566921184157310 242703188173460182) (.w4 164178760621033382 99573785464081066 109150939544357606 43419935471245202)) (.seq (.w4 197951149482247374 171495052880978690 7389578288666118 27515044674346906) (.w4 31315330257196606 28789142184599474 211041909113298974 198378322537289594)))) (.seq (.seq (.seq (.w4 493579975333750 210904749319070154 198235197229831674 26247900223938483) (.w4 65056263795186586 167831411280119118 126878060634505854 65941949487321658)) (.seq (.w4 171497646885767042 200381422269044230 24847779567705933 268885085399747542) (.w4 88879952557574670 212308838598514650 103519829457180534 277887534473874354))) (.seq (.seq (.w4 308856954532729402 106899139730672238 279865783461806570 43419935654611778) (.w4 44404037015373006 315328383649781642 198374723450509162 217372299918477791)) (.seq (.w4 103515723410118962 197952287515282354 295479699040704362 210476176047805194) (.seq (.w4 284783040270735667 240595858098684542 208228039785521074 198234797597726486) (.w4 44686255135987566 289429576270814938 211323379833442614 295479699040707146)))))) (.seq (.seq (.seq (.seq (.w4 210476176047805194 279865783461806570 88920179049833218 296782564482425073) (.w4 23862587140145485 45536650009452746 277889385637022610 212304272908289586)) (.seq (.w4 167830775606610126 279723164970721522 212022381310970314 295479699042274838) (.w4 210476176047805194 295378844753662522 23862617149218637 138556742344051670))) (.seq (.seq (.w4 204289520442613962 242708247759886094 279720768283675518 106899139730671490) (.w4 88173357197494478 126881316161914098 171495052880975354 23855362022544902)) (.seq (.w4 217374172648770514 103513812357160286 197952287569284018 43982236846462826) (.w4 106896176321994958 108158862377817950 294635390230106151 11754833808924130)))) (.seq (.seq (.seq (.w4 169663481190089370 226384872261490638 91978182974184310 79876652950033114) (.w4 43558267719057898 67627230136830790 279725046260631378 279861505714886538)) (.seq (.w4 210481394523508246 171494670532024170 242711069456406022 68894215429366530) (.w4 88913839678096630 17104275630654177 66923882129853398 43422254717017754))) (.seq (.seq (.w4 43283931019805922 260576892120401118 199921375478093706 210479581872458282) (.w4 211182650922961886 108160017718514442 68894215429364466 232431781561207098)) (.seq (.w4 43700310924138378 210474917498914002 88635487207888378 53270932572145241) (.seq (.w4 218217897407482286 106609405513241138 268322655225577806 197950539595449614) (.w4 103515723552461578 202879572781501362 238203199660329430 272829222676140610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28922509579977578 280842995895436514 125194463617556434 197950539595452610) (.w4 198374723451557754 315329749614136306 23999591182337214 145740517528246786)) (.seq (.w4 222441860373355790 68049081814292362 43418844515993850 94508081772038346) (.w4 92114118716623466 208086731140695642 32729418367047446 304354243874587114))) (.seq (.seq (.w4 197953700597007550 108160043488318218 105345169276084666 96056430368065446) (.w4 218251372416276374 247915556147102941 171494670628490726 269170059743434246)) (.seq (.w4 205128662525218306 43561244184876938 93804394330260690 57212600289003950) (.w4 268322655198054082 197950539595449614 68898407405785866 202879396826908986)))) (.seq (.seq (.seq (.w4 17241341146106326 101410785949188110 96056048357278966 102110065586316034) (.w4 164598963129227782 197953700635938278 242705099535880970 126140216369809318)) (.seq (.w4 294215466776724134 121249231263567918 68049081930684594 43418844515993850) (.w4 94508081772038346 92114118716623466 208086731126411118 17241341146109682))) (.seq (.seq (.w4 210482201989808142 108162813717190138 105345169276084666 96056430368065446) (.w4 17282186125183290 260612033555535905 289153306742954381 71324403305450)) (.seq (.w4 260579159939948514 99293577249227430 126179144916600798 43705340437400022) (.seq (.w4 218503929507945426 67345351418251882 90565898984824626 127163894989653302) (.w4 123643121349365282 42861718669694646 83112146236673058 210476008448788958)))))) (.seq (.seq (.seq (.seq (.w4 211041913434606558 211605267127408498 108160043488318218 68900623650202042) (.w4 28500579510748406 71578045449354 55107490856897422 205692591634710898)) (.seq (.w4 76917738328364766 254385001117322194 65796474539679830 45535421559407834) (.w4 9922291665407934 105351280820423578 202316304977954726 211325995369567990))) (.seq (.seq (.w4 101406095638861318 55706484087264762 107876086051439749 65803664301689810) (.w4 37930262831891674 212899590243510 27796498043305994 109010013301572430)) (.seq (.w4 37367051079458174 220748865756791674 198091276989432510 211464521048856066) (.seq (.w4 105345267866867582 104644496795830182 197950372040214842 32730891642017642) (.w4 303783567557984270 265678557337291666 130395982367494465 49471136507823846))))) (.seq (.seq (.seq (.w4 147847972258256498 31323675611662067 254387711311414450 16257089058703182) (.w4 105345267791109018 211325995369564070 101406095638861318 308858041266411002)) (.seq (.w4 45531758189151790 57739465031877878 254392525763447614 23715016403128254) (.w4 152181925956094934 78007364945866 212306828555395746 71004491888136850))) (.seq (.seq (.w4 65936846922777982 62561062992676686 45536684379021982 68900271336393618) (.w4 206819917636764918 197950372040214842 265678892596008810 155450575539871825)) (.seq (.w4 278593180451931050 79590092805049070 268036563100828906 154038214015518530) (.seq (.w4 155733476226959886 69316487954366466 210473667891239042 68894215433688570) (.w4 205620470 0 0 0))))))))
def a17 : List (Nat × Nat) := [(83,3568533044368687896832919137004821156274110480),(2108,129968934488484558157488273),(406,4645176931971417271429219370999854),(1851,129364397782687702028886161),(720,8892060306388741070913),(395,596730927219317694978998001697),(1887,596734554624105462155771912239),(1568,918020583453510592498537385515343976269876286206375969780479310465011411840839791616650025562003183207387182606619598854)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 202316305129478273 33284903485246390 32727567055913946 104640021535195150) (.w4 283662457438282170 265649746839017334 220791557831199554 10913153455686049)) (.seq (.w4 103661902865302658 284507998870111330 27515430961742074 31315051084316678) (.w4 198091341339106890 15974046476473970 493579975328118 198235197044367818))) (.seq (.seq (.w4 26253595531485054 308856005270637530 155445176652963791 102114421632206978) (.w4 147853474068236814 26255128736891342 202170765772655578 308850954562377326)) (.seq (.w4 265649746937185838 220751511542107102 210901167266402618 99433897116410626) (.w4 102107043044853582 106468625197894158 202030767018675202 283905733938452086)))) (.seq (.seq (.seq (.w4 205829141542535758 107172802340528206 8797237895961106 28781656072978594) (.w4 31459581028794374 141802453703787386 15411504590160606 156010540307645090)) (.seq (.w4 199925709195647106 304354243874587554 198234797614499374 242711069455095666) (.w4 104644634234127606 212449292625583998 210901167266402618 311667494120563458))) (.seq (.seq (.w4 23714488226224526 108868184769895374 45531826696689330 65379042548058998) (.w4 80856717236045630 43700315193018578 90572135133940326 42859326320478770)) (.seq (.w4 55665011726418214 108163204584115166 44686255037424058 104644634235049582) (.seq (.w4 83111540827037566 210901167266402618 42300378109682434 106471098976246166) (.w4 296329905078865854 106750774576355558 155166274318044030 198375938994411370)))))) (.seq (.seq (.seq (.seq (.w4 155692237173100742 39481566601087094 27239505305078806 28367286449275090) (.w4 32721468376285966 304345761314177914 198230142006526234 211605267127277422)) (.seq (.w4 68900271337573362 211325995369563382 75366567900550662 107455127541581178) (.w4 212308739857259790 80859998614128850 83108297992766682 224970947499198766))) (.seq (.seq (.w4 151083126309459570 197950372040214062 155692280232089450 109283967747557902) (.w4 83107185674093878 101407530268954938 108162800868984054 16827442462958338)) (.seq (.w4 117591100265398562 197953713565012278 44693775709968246 77759006568123203) (.w4 24137074130454691 116460965323672826 46515511831371382 43981279056823858)))) (.seq (.seq (.seq (.w4 251851073294241030 111675688981176274 114212008975993990 104497896498069790) (.w4 171494670532024158 242711069455095302 104219204692681474 115905140918098935)) (.seq (.w4 197953743629783182 110516650179893110 198378322704014450 211464525331634054) (.w4 99574776319154930 90988124194276578 280847935299454410 234684458524153738))) (.seq (.seq (.w4 284504103379733946 305049216827327246 197953700726901714 315329749515965194) (.w4 492729583469814 303791294212809162 155311633234691383 262548097488064838)) (.seq (.w4 101543766694501946 205689181460563570 53131552253482718 212028213920598438) (.seq (.w4 141653469687906418 123642580212060414 55661687646915758 309129895349388046) (.w4 24700165816127298 313633984617319382 308848433232677178 210476094493237706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 171495082933688198 315329749614138886 112210649603441910 286578144118374682) (.w4 305052635734147074 308855824966294738 197956900287612214 232995040701424058)) (.seq (.w4 137430159578303662 83105978839401150 46945240233738378 303787909580921846) (.w4 278417031978230530 13162109924606950 86773382555704486 260441849799575018))) (.seq (.seq (.w4 115484478775559582 105488792787158946 212449687835315334 70731709220050) (.w4 114214907918360530 43982237011088890 106898972383446238 57532502281361246)) (.seq (.w4 208230483778276561 212306068360599314 76070234059901090 112807533034802102) (.w4 43982236837025274 79307479548232926 44545281268057298 106898972383446254)))) (.seq (.seq (.seq (.w4 35155241632864094 287746610546278821 107594499416596522 198378322449206198) (.w4 211041909220513654 293051089505294194 38181996292806986 25403793215128606)) (.seq (.w4 107742718734175070 14851402128234826 198089086563713394 105489209497687554) (.w4 31314454280609826 286611897219089446 242705284231138574 167267842833581866))) (.seq (.seq (.w4 212022346950183118 198374723450511410 10066138527501278 104497896498075130) (.w4 303791491530820418 207805256246133799 292947455178774678 247882842513540582)) (.seq (.w4 107741215484871970 292948661878987410 105483527074024658 31320540322008198) (.seq (.w4 210898715012562946 58055917127142574 45107702941157162 43278102740535022) (.w4 212022381310969546 171495052784115762 10066138527503878 104497896498075130)))))) (.seq (.seq (.seq (.seq (.w4 303791491530820418 227785036030706391 43982434579585090 171495052882019550) (.w4 261423480624485894 239330376142094978 206676289531090834 117308297886369058)) (.seq (.w4 57492043562419238 9784444548352950 211326171375144038 286611897212272978) (.w4 197950762934144270 43983504026444218 43278102740534494 315322654315321226))) (.seq (.seq (.w4 171495052726176734 53130773803406854 23715003484015866 43841069854033506) (.w4 117589614041175946 10203766415368242 106896558610385818 315328396576232954)) (.seq (.w4 256221429130953974 210901180201241870 211464525331634054 70018431716590295) (.seq (.w4 106187008361303278 68751055714585810 116849398971698106 50175042858975794) (.w4 18792008846089646 106890915058879434 18825797388015098 70055527299745953))))) (.seq (.seq (.seq (.w4 97467619339340137 29766427721141246 104926396851363962 115484019390619750) (.w4 53411974939869646 308851512817944690 211326171378024902 212590459639897338)) (.seq (.w4 208227464324391406 32727567143999554 93944874264500082 45107702941156978) (.w4 43278102732539630 212022381310969546 171495052784115762 107313277716338182))) (.seq (.seq (.w4 55661678821180266 4856223069179054 315323706595672078 57497717378589114) (.w4 105623937121881074 70724167796859614 73656570813386 114217321632306738)) (.seq (.w4 211182650922961886 32724646560336822 304344833605305046 315323706365780410) (.seq (.w4 4014168778639323 211886342713967058 309096808162596346 24700178678219642) (.w4 68753748493403694 492664965628630 65905098 0))))))))
def a18 : List (Nat × Nat) := [(2035,14890787562679402231194588872290676881371640889373),(317,1085447231299461185),(552,8397430139612089998926223772950558),(395,5731661777635492532052869163951790628331077664),(333,61660972833068763046223905),(720,596739088723118315521301815343),(105,32154463441856784056067880604842454543719498899490),(1618,4750388159502319998598162032860907564866617482),(2081,6860835154654933466372119685442797558948890241899450542851125373554341554719539134494),(328,318538693350461462538641255704462661664841),(408,4888461854507842258626720020422689),(181,673501648577877163503996231712),(488,45199187899009714935088967022394179601),(502,1477478367117187680102837080203216853540186976534999072796)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 197950457848596441 105343373979754938 22455215432239938 238205764735536058) (.w4 46517014923778518 272825967184775950 218502915729458026 73656582472570)) (.seq (.w4 289991293601912714 106896545635830902 211605267127277058 242705082356011786) (.w4 32730891442785206 4856223082813334 46945223336853518 315323706496583266))) (.seq (.seq (.w4 280847935329306587 167275187286514190 73407507399438 43277733340447954) (.w4 212025774511424734 22448344512270614 220467373866160910 70728406901784690)) (.seq (.w4 211323804938344286 242707852584884090 2753806423100338 492729409410966) (.w4 57492696647672266 70765395186488826 8375008005398405 155304533548008514)))) (.seq (.seq (.seq (.w4 262550532710140942 101549358710464066 43983503854470810 43846004909083342) (.w4 86912561178938234 28640205779307058 141657038848461798 114212245072449286)) (.seq (.w4 5700136750096278 211116995577390 31315051113676802 24136949574738514) (.w4 70723841359282850 492729409410966 101403114897875402 198094055928960862))) (.seq (.seq (.w4 171495091536336762 303785126447879686 101437908677892850 117876977362603269) (.w4 106893607879778354 286578466457458170 305189378905931778 211886342744906866)) (.seq (.w4 303788322000147962 101409900912122610 15096254936195842 211585154619758) (.seq (.w4 105489192317165458 153897124290954231 149115142186141130 197812632478619118) (.w4 197949031881181146 109284023642950658 279857803421746366 260964243644418882)))))) (.seq (.seq (.seq (.seq (.w4 76921208818436790 289993196196009866 171494670532024158 301361138299901446) (.w4 15448591588329650 123920700761644389 125751087172618210 21181629820772258)) (.seq (.w4 208086730951822850 304488319939844162 107734949016049218 127300934543805858) (.w4 284506981143877226 309981321076736346 21604044395585682 70392366825974))) (.seq (.seq (.w4 256212732847128710 211886342744907542 211323783548573178 105490154476345210) (.w4 229050762702029094 279862979045688930 101404695441900738 260962633031681270)) (.seq (.w4 76921457918937782 123642640341342090 171494670532024158 126144146413524486) (.w4 127300938834706870 79115632973418 256213321275736190 229058433743126662)))) (.seq (.seq (.seq (.w4 197953743629780578 242711069552613238 10345509018469622 279862983340524738) (.w4 112767668406258498 236798733346736306 99015950656149218 301957385935461802)) (.seq (.w4 14147156363643086 96617627973648630 117306034466783234 305758664087112242) (.w4 289993196196012066 210476399305886942 171495078638717918 212450645444204038))) (.seq (.seq (.w4 14003386547085703 23158427154579586 197390359838789382 197956492239374298) (.w4 42717162799571386 101409900942393638 271808490365854466 233560152014129810)) (.seq (.w4 267193143167230486 264802689157631186 101544518144559446 44262303105223278) (.seq (.w4 71710961894642 43841048366482662 212029772993726990 289993196195876118) (.w4 197950539595451566 212450645528220426 221881245803059098 4433233297608054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198378322697854066 211464525331634054 23715354749147890 264660096065933590) (.w4 88174602853359006 43418874555992270 212022346951099622 197528838180639046)) (.seq (.w4 280003269845390834 57500478953030098 42863105944524698 109283963240121542) (.w4 197950539595451202 303785169482093322 101437908677892850 211604858911399917))) (.seq (.seq (.w4 492729612176370 287638708096410058 269728518202532553 211465500372705102) (.w4 4865010538321798 39342577073463330 304344833631262258 155023707185021218)) (.seq (.w4 303787909682897666 167796026244142962 24840899249249778 109002385265591906) (.w4 211177600043260658 4865010538321410 289435915773083662 10209916983906614)))) (.seq (.seq (.seq (.w4 197956900287614222 167795472110393194 285351612066898082 77973084378894) (.w4 169666680896036314 108162809446990942 101406370698173170 93944577788550926)) (.seq (.w4 43983014251793126 88175298582487246 126881316161914098 161499491420411742) (.w4 225110130316092110 279865783461806218 211880600301019578 211323392666312738))) (.seq (.seq (.w4 315328778710224142 306429178105370106 214702153331443502 198374723450509278) (.w4 277893271629433858 91973978170399986 207805256171594246 161501123565393678)) (.seq (.w4 225119179762368994 45108269917995146 83388286889426958 83529020082692554) (.seq (.w4 67625782685534830 279724590715963218 279861505714886538 295482228859407630) (.w4 211883550943024990 171495082946139642 242711069455881734 295516635739661058)))))) (.seq (.seq (.seq (.seq (.w4 55106983812466833 107313960596866582 285770758161112878 107597136321518342) (.w4 10347394504395738 47076997049027806 101404905864629382 286611897221186426)) (.seq (.w4 303787909592850638 77618496553949938 43841069843291778 106890434061080458) (.w4 315328765968454410 278176215305913590 47085763045957882 352507572429059))) (.seq (.seq (.w4 273667600218262778 107173223301324694 107741215534290718 22315582792997522) (.w4 117876719725248874 211041913434735754 115897637438035826 211326171375144038)) (.seq (.w4 116179095242605882 286611897212275522 303787909592850638 58056518248504050) (.w4 43841069843291778 43278102740538002 44684464208025482 315328396576233310)))) (.seq (.seq (.seq (.w4 107741850110102494 116882872794415774 53277482425720622 118015760673217730) (.w4 43981420795338370 286613331743014914 112804505242900362 114212008975994086)) (.seq (.w4 10203766415622430 197950539595451290 303787922531096438 101402724305804018) (.w4 5427177839501518 103797305724960958 78047306089825922 107453980849931578))) (.seq (.seq (.w4 31315721153217390 280843000195514566 107735885218385158 199924072843911954) (.w4 115906171548934178 211883550942629038 211182650923095546 171495087241238390)) (.seq (.w4 315329749431424518 104225127505396982 274799233881015202 103795444930421178) (.seq (.w4 78047306089825922 161075900244624878 314487270121341774 157843434903634798) (.w4 280842613876399694 105624002703333442 8331263148034 0))))))))
def a19 : List (Nat × Nat) := [(253,139193234522985467997231981080365062160511890100666406),(1627,2854808480750473952684823665843345966649384976),(109,5172640919436472786624569089958042),(1902,348487363372860589927346638886997078908963),(1989,281787698410566190643340245770274120925201),(720,8892060279998851325999),(2043,21270224080857965830300987232643850251),(2099,8892258474118194208833),(2112,22198369857261091171315026799361619945819717642801644376768542),(1952,596739088723248919910495559713),(48,40046482348612446548361683234124734480),(1939,5849468053412566171381639974955167789512367694829798059077805764643697161269258028143795722421372767239441640841376309610572895744131089)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 286618765127786061 197953743714588210 211464525343954434 315329749431424894) (.w4 295484840149583094 493579793664914 6835039128068554 43841069854034542)) (.seq (.w4 43278102724805890 212022355540379050 51058577817016158 107174919770282509) (.w4 52151921750903322 75116856149166 248622082801863634 35396386730086678))) (.seq (.seq (.w4 16820941197875042 51023432078790850 212022364130577166 211182642345088862) (.w4 242705099535880970 212446333237928706 493674566066382 109151193162392010)) (.seq (.w4 313496553183871170 198369698190267150 4865066419295738 303790254822064142) (.w4 38492929309049027 246364287032954130 97462340719675754 101545372870183086)))) (.seq (.seq (.seq (.w4 30760725456423286 250302965433043358 35263311469413450 107734940325577950) (.w4 199926349107104314 289993140361568290 210901549530418398 211182650922961886)) (.seq (.w4 211746008910862198 108160043488318218 101402724305804018 33285414672998606) (.w4 274799233881015290 84766225105756602 161080555946444270 30760738520894442))) (.seq (.seq (.w4 250304425605925278 161925148551086970 313496043109026746 289432746070710526) (.w4 211182650922964870 107600267527919478 295481451619621618 493579793664914)) (.seq (.w4 6835039128068554 43983332081080762 171495052882019550 11615349494617606) (.seq (.w4 197390789381003142 102109794905200110 24283884958587766 265925526646884110) (.w4 295481167958837422 315325437324625814 23856611731412474 97462796036014714)))))) (.seq (.seq (.seq (.seq (.w4 16826232597580666 93949182070952270 212022364130576258 198374723438843742) (.w4 308851512761328386 304344833612251274 231724483165888130 171638934204874947)) (.seq (.w4 492729601425602 211323379821781450 231767845166457274 266630193282226241) (.w4 167274646277785126 99574193307584854 43981790149936362 43841048366482662))) (.seq (.seq (.w4 289993196196009866 171494670532024158 212590459639895558 247348874029596867) (.w4 161782559755804126 16963808855790066 4440100975348666 211889121586118658)) (.seq (.w4 108163213186242042 43841069887462130 198374723450509194 99011561303085563) (.w4 266776329512492442 167271446415348038 99574193307584854 43981790149936362)))) (.seq (.seq (.seq (.w4 43841048366482662 197950539595454346 212450645528220426 262549629647951770) (.w4 285205879531178830 56932164532241018 122795866000130486 224828530733416530)) (.seq (.w4 32167198551777742 70392392123286 1628048159867026 127300934543804986) (.w4 123643121349365202 55386358691206762 42715139868262594 198377875976293410))) (.seq (.seq (.w4 211182650922964830 44693775709968246 236060339616549698 112803478526035258) (.w4 107603449929469190 115898754315127770 197948641130258466 107459521437442818)) (.seq (.w4 266771025424589587 107315932200242458 58056028652374358 30892817398434574) (.seq (.w4 280843000231822570 44404024077523010 212021028455122142 289993140518590002) (.w4 106896545635830902 211605267127277058 242705082356011786 295484844547967810))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46945240233739170 197956900287618690 213013435579474362 316171704860611042) (.w4 306740167060032490 31322661768993358 4295716895003078 243274315661904886)) (.seq (.w4 286617996307405054 211182650935943202 101408767228057462 493579793670350) (.w4 44692538520183242 289998865627423490 43983250484824438 44404037015373022))) (.seq (.seq (.w4 198374723450509194 149118479356824099 31323524198012410 242710545454661634) (.w4 290693413197127886 232999744769431430 46945240233738378 274799216885040374)) (.seq (.w4 289996043834303234 232999744864456146 304344833605312562 46945223250220550) (.w4 197956900287618690 280844396303523891 7255205942630950 266636154713214214)))) (.seq (.seq (.seq (.w4 8658093842041246 286614706340167682 116182398077181986 197950762842262750) (.w4 212590459639895926 43841069894535950 84092004395977162 210479384244716778)) (.seq (.w4 14253208860037898 1900095692275718 135326205387670162 161924504228532366) (.w4 216070767161183454 288723226061379038 4573970519229198 124486008856576126))) (.seq (.seq (.w4 115901094949227590 109283963270530242 198377875804201010 315331613543831034) (.w4 274834147764143350 299704035609353533 273664709873306874 13302868778227778)) (.seq (.w4 285776251192019958 107601238014631830 43419935527470706 211326171465319630) (.seq (.w4 242710545369727866 284782614881176474 303788313409951230 117305429020708014) (.w4 9784697900833170 212022364130576258 92118740044683102 101404905919029454)))))) (.seq (.seq (.seq (.seq (.w4 197948641317559938 117735256387001955 293229204931026522 43982237011091246) (.w4 43419935527470302 171495052882019534 112802533682910726 56514048611030522)) (.seq (.w4 63267980036218430 90566921229375218 55805676415421718 79306912611501954) (.w4 210479384243930322 68190124349002506 286611897219096194 104504992057855150))) (.seq (.seq (.w4 112802533592730726 197950372003905814 111719398959547638 66922301417004845) (.w4 111678798413503190 104497883709113658 43982236848036594 171495052882019550)) (.seq (.w4 68196330477786630 44690193518759142 293054078873838338 107738127262091010) (.w4 305619094829081322 105348433254616198 274793040645916562 114217218501313402)))) (.seq (.seq (.seq (.w4 303790886083167478 117976643397556978 117307812640922698 238198862844206322) (.w4 90564584697569070 107315931931937782 30759467264712634 46943054199464430)) (.seq (.w4 68187315284806790 116187629504498234 211464525331631278 303785169397553022) (.w4 295481451367570162 46516778652212866 167267842833582702 212022346950183118))) (.seq (.seq (.w4 315328396576233310 58626102907079646 158265896416911462 55808455103939874) (.w4 45107702941156978 43278102740535022 212022381310969546 207804955472762718)) (.seq (.w4 293057227032434462 293124218725926658 293090241218420473 107318925748279206) (.seq (.w4 314486746135331662 280842600787020826 16959823210158146 225109614872169402) (.w4 211889121586124338 211041913434740218 211605267127408498 201165810))))))))
def a20 : List (Nat × Nat) := [(692,10921391318323914211363),(637,5664737771612411887271361173508163836778201212),(1952,8892105351730863611969),(811,596736065818273468589659398160),(2082,329432215297266972151610769011646661804170),(1534,2513952235671879312318964912774576604194634417971523501767929196731328765770802114127283290183903202580242436)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44693775653083129 274793161071987522 212022364130577006 4861497264379742) (.w4 10212755772998562 109145102925761710 21750979487897595 27796493616611330)) (.seq (.w4 293089090260901782 242711069551697710 104219595502592206 150943037356840438) (.w4 197956900340439034 19492942289673858 153059348089733774 106610496688038086))) (.seq (.seq (.w4 213008230945200738 171491956255168430 242705099450553862 89440737643009946) (.w4 90003704800676582 98205623512008454 284644892378203297 27515465407861014)) (.seq (.w4 155585295595936362 204427479022246858 230604681913505682 199640733670245358) (.w4 197953713481914362 108160043500246526 99580159210228546 44545281268581602)))) (.seq (.seq (.seq (.w4 43419935527470318 171495052882019534 308851680517101062 10212755772998650) (.w4 216000040959544494 167971319799940157 168254001738748502 103232693829703714)) (.seq (.w4 207948218244864758 250308291264586474 107737770738123850 286617996246319106) (.w4 198234793417318434 211605267127408498 44693775653083010 274793161071987522))) (.seq (.seq (.w4 43841069887457106 198374723450509194 304344833631256714 104225380920394018) (.w4 16961840764131322 242248910657884262 155590033015767682 306458996987725494)) (.seq (.w4 207805247564750646 2149454062097914 2222656497847158 106191174542891209) (.seq (.w4 242318028332931814 106468599526527301 240309989506226918 2181562162282590) (.w4 90003554582468310 147707200425498514 92114767321174294 242848529924559182)))))) (.seq (.seq (.seq (.seq (.w4 211886724824504314 242708252053935610 105351027412239606 89441712602160770) (.w4 45107702941157998 79310679346185966 210479384243930322 106899745464849162)) (.seq (.w4 4855561462424138 10212755772997982 138098779916930222 105348050932277994) (.w4 286611897212273514 232853458183461618 199920890209699418 295484406460122018))) (.seq (.seq (.w4 46515103557163478 289433514701294402 4861909618464630 114208783468920846) (.w4 65945136424624570 210479384244454626 166672587353690890 306461006993497694)) (.seq (.w4 314623785704562142 44693775709967866 314618743553041135 138141483678630010) (.w4 208222860142774842 38639108683798294 105624002581169018 199924472009001974)))) (.seq (.seq (.seq (.w4 198235218691301330 242708252053935986 65943899493305154 43419420017625710) (.w4 493579793663182 303785353990447562 44693775430654422 212022364130575658)) (.seq (.w4 207840139844851550 284504103419322157 272820576807093006 295481451551984626) (.w4 61151776613670530 210479384244978930 10212893396243210 207803031450619054))) (.seq (.seq (.w4 98209205558509678 141656978620225937 20337368101880490 239751051051336330) (.w4 98169146298539486 65938728176913438 232718862388758402 43841069843285238)) (.seq (.w4 198374723450509194 12319037802876678 303782180283547662 68196330477784238) (.seq (.w4 315325437377581250 98976635755238906 77057101421813150 261566899263833766) (.w4 218501429713635078 301675502857292714 147706075031998798 232715778655325958))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308848433239621742 167269990285779402 62419496381778262 89441540812768514) (.w4 65937577118991658 43981790149936362 43841048366482662 197950539595454346)) (.seq (.w4 303785126532420362 101402724305804018 105351027515791254 269584936393088642) (.w4 65655363385232094 106329493941067938 23996431399946975 109010013127642626))) (.seq (.seq (.w4 105349416901613054 68193573211018854 123927744514952678 211458224639902178) (.w4 198375938890078086 107741215466657558 304344833631262258 123639247275229474)) (.seq (.w4 211185872148432130 109151545368974850 126038768209398495 67345751060323806) (.w4 65656046255408346 125188076862511798 43983331214595578 70161514219248306)))) (.seq (.seq (.seq (.w4 22174849694375518 13300425207120466 353031565938178 284510159268938626) (.w4 76913576424702734 97890561868890114 92118847446780930 274793040654305170)) (.seq (.w4 225110130283322114 171635833319522442 208086722532284278 199920890209703710) (.w4 10212755772998562 45110138188270662 198235197229831674 208118741622399182))) (.seq (.seq (.w4 309413371845740633 293967750290808994 56930382154237557 60448187996112746) (.w4 23574257413852578 125192148620610518 22589576206126591 304344833631262258)) (.seq (.w4 32969602594051954 27522861275219058 60454389879472130 293934094880673278) (.seq (.w4 104222460269104674 201750404441118570 125188076889511530 34692806895274818) (.w4 16962649292080122 211886741911836926 207945692998210318 199920890209703710)))))) (.seq (.seq (.seq (.seq (.w4 10212755772998562 45110138188270662 198235197229831674 67308720933118158) (.w4 240597765118561086 284783040270735763 211183041765250558 288442738691446555)) (.seq (.w4 22453979534664274 33851113522925058 2891133796683294 221872781674351482) (.w4 207945993480113526 243270849723570242 4856441960465402 92114767323660302))) (.seq (.seq (.w4 171632740862722338 210901180098874810 198234797699307398 211464525343954798) (.w4 44693775709965314 274793161071987522 301672397733528835 67631770010196850)) (.seq (.w4 43841069887457774 198374723450509194 91552483030637427 46237279452205458) (.seq (.w4 43983332102444538 171495052882019550 76918222638519814 295761711073527618) (.w4 213289705921906362 90003554477738590 164313828941305922 225112836013103986))))) (.seq (.seq (.seq (.w4 289435391503695998 197953743694403950 303785169494284150 101402724305804018) (.w4 105351027515791254 10345509018476162 65936889871402182 43841069887457154)) (.seq (.w4 212022381310969546 267794309884221278 164454703709232801 275957071263765062) (.w4 218497714554085697 68196519587418854 65942920149933730 43983332085008258))) (.seq (.seq (.w4 171495052882019550 107319160928704006 266768594224876286 163897638056954382) (.w4 116183819754741454 211323379834360002 212590459639895930 44404037015374606)) (.seq (.w4 167267851423779158 106891443148753102 43981884814467454 171495052882019550) (.seq (.w4 61581057761187334 65238334931404658 63270642940316254 68194861716670974) (.w4 232751723377003066 0 0 0))))))))
def a21 : List (Nat × Nat) := [(1049,89468037679709506360336401),(15,9887783610472252678154),(2088,42373929477354033591873616861904216218),(895,2843668996023875622262840732559075887133712430),(429,174245343363389509852968277045878733406234),(1636,344405304643976035507834145937744536387630),(1478,174245675670388456081936493990444548751386),(320,8892060297042892234817),(1902,72843758084006702026924097),(1960,64306597098089899910098462774164791342),(1653,505238390875443922243074800036815604423028124562336862210796519852331494185544754986383409184)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93944105530104277 43419527412778282 212022364129920226 108162813717190494) (.w4 101402724305805754 109291045729673422 45107672845059262 306321648414001027)) (.seq (.w4 90567818694428846 2888865081821322 103232972789717718 217370710830555654) (.w4 167272984127936286 99291683220293246 43701406114711762 264800283814857342))) (.seq (.seq (.w4 314344050057612738 106892469890780674 105345310913271686 123644126443148902) (.w4 110555351056323342 125188076889509410 204603164686486030 167267830000061177)) (.seq (.w4 76218792637696090 108158686183884974 58443169490470802 86908283182975178) (.w4 123923106102446274 4293011034669138 63124614258301182 90570816604543138)))) (.seq (.seq (.seq (.w4 127300934543804986 123643121335733734 67630520178120298 42714143435982018) (.w4 274793160838810658 106896176256721102 211464525331634054 44693775709965314)) (.seq (.w4 22307611576929091 294360469300121858 86907467127393098 2889445928536258) (.w4 12882241300533578 42996610793674998 284506933813118142 27515164698419658))) (.seq (.seq (.w4 70392366959162 4433387654025414 16818179542557154 303788313398024030) (.w4 283662843933166494 114349520858584950 44690193717988162 55946027163353567)) (.seq (.w4 253540932712466230 226238276438786090 27233105721236014 141794327435354574) (.seq (.w4 32167804220937778 493420905439906 5137066501406742 256212689907941502) (.w4 211182650935938014 201332384046323578 104644634235049582 212449292625583998)))))) (.seq (.seq (.seq (.seq (.w4 114349520870248762 315322856047707382 141763980354718530 197950530882183150) (.w4 78080175618334590 98025947947408565 225393147078576222 202313384429422762)) (.seq (.w4 151088129902450298 314730387820451322 151083774683447938 16959380734416474) (.w4 304344833605310718 211880600301019578 114355263241920382 289287271150854914))) (.seq (.seq (.w4 101404553864877934 306711778450937346 243268010885972010 303791156482211978) (.w4 198375938994405666 197956900340436146 306779006512727286 303791474497884441)) (.seq (.w4 68188676866769186 16822684858781894 109007225697149698 2885248727228942) (.seq (.w4 65521068373905342 67484959315003486 106329558377634054 202316305133279110) (.w4 211325995468525882 151086248668763654 102250528070669818 28500692433443662))))) (.seq (.seq (.seq (.w4 67767753050754022 141794271520563094 17663214091704582 106609366858399750) (.w4 39619447689773058 314056111432204930 314764153740792090 207384095864201742)) (.seq (.w4 68193749261158970 16822684858781894 211325995276638978 199924068478948870) (.w4 10212755772998562 44690193717988530 211185872058518430 101262677165839874))) (.seq (.seq (.w4 78046279749535562 151088129902450286 43419569298445818 65374000068757362) (.w4 208089153398181822 202171783725253290 92115879625168494 151083774857515322)) (.seq (.w4 492729612179034 283656719448220106 44687642398496630 155728794873960314) (.seq (.w4 315322856047713010 75196428262902594 76217109039090494 206855235054667950) (.w4 213288988662630257 92114681426937674 41166674256299922 2891138195857414))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76920774771146874 206818439992248130 243269509626268502 242706551134421954) (.w4 225115713641189482 4856441960465402 211883551030050830 211183041765250558)) (.seq (.w4 207385959879219066 104644496795833970 10209521858977662 16822684712897714) (.w4 155169225003174458 315328778852961090 65796191234987639 147852812585600218))) (.seq (.seq (.w4 154046774024012258 155449308462385678 42715139868266834 92114767228636194) (.w4 16822684858781894 155171737524830498 315323706406669214 210901180157600186)) (.seq (.w4 211323379834358750 196405419646752634 197672526311760315 23301325275731434) (.seq (.w4 171495091536205674 315358830655510022 286339248391658617 210900072094434274) (.w4 211183041765250558 286330912126312395 315358280838745090 36246480993977517))))) (.seq (.seq (.seq (.w4 170367679841502178 109145223098344194 85506297650315966 234686816395659498) (.w4 157137745939596514 197672272968484062 303790585410950634 211323761904124566)) (.seq (.w4 198374723451688826 42720014804913154 315328825922355482 124767071439724575) (.w4 243412454961123862 69313215191647238 288835480235611998 34980427728358374))) (.seq (.seq (.w4 197671830521057442 202738534765762906 281517130938780598 16541626422595742) (.w4 42717128667634010 82375444732641982 43842375722796258 212028214050360426)) (.seq (.w4 128144015073281330 171495052795252806 108303684378498566 215539465602895155) (.seq (.w4 109149706880353286 118857075129942718 36241193928396083 118853876432050158) (.w4 9922291722952734 42717158563709218 301258014031053502 42717128664883786)))))) (.seq (.seq (.seq (.seq (.w4 255091646786798270 108163196076233450 24708622871338955 281519355573772874) (.w4 301253565365424286 304344833634933202 301292516347415554 27099785496952973)) (.seq (.w4 23299839173659954 108160017730705286 42723046964797850 211323392707993634) (.w4 36241193928399955 162763972798912494 108165498192600146 286366358237547550))) (.seq (.seq (.w4 197390359905112357 23301325257646006 171495091536200138 303818356610373126) (.w4 162907450399203137 108166030700642774 289295530211607742 42292900789198794)) (.seq (.w4 34980363490493446 9790878584343858 108165497921536282 286366358237547550) (.seq (.w4 253962135709091377 76351481347115398 118153577621558002 171495065765482354) (.w4 16544477327496710 15552478442100206 232569805461323878 42717046990242786))))) (.seq (.seq (.seq (.w4 3624288834880190 88179340146841357 22308251290638302 44403061975746714) (.w4 212029858872103602 162063107079478322 211323774970043194 202735652842967818)) (.seq (.w4 104506323237799102 3589104462528802 146721161836011991 171495052844142474) (.w4 69601960650970630 46796922168870278 128291800602970422 121530203596197202))) (.seq (.seq (.w4 85185027548059238 80293346551858402 231162662638391058 210479384465840678) (.w4 202738534766023434 124764275312461191 49719180393122778 255797361392326794)) (.seq (.w4 118997817886050458 108162813717189318 9781558245395382 86767248279967642) (.seq (.w4 80293346389460458 142219374625491942 202600206788925866 43841069879334530) (.w4 198374723450509194 142217355996073931 64854154 0))))))))
def a22 : List (Nat × Nat) := [(554,1551062102158352727552668573581778391370768395705497419793),(1469,42540468506025561583622596497933361276),(464,23386713758351821592630693377727673181008822648876),(768,132497661304897),(844,39881038839939813928847854325293350928),(2034,4158319869088288338114240248815663),(1804,2676369850559278234003466455468429020124905488),(25,314471228533746656714607157281),(2165,280426735299220865151480680010273694015521),(353,2698716874492382248992735129825859863081893916),(852,179608231658714842850745267040010366683652403102941200),(1570,179608231658735262119416670305233270675571542044426268),(1010,2698716874492382187090896650621648358206586908),(494,11651495929456498781702325599765592712813487533252423517293697291186847772)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44544929097385913 212022364130968802 210473023640898898 105486048389436170) (.w4 9922304411508682 42124995225125142 232575277283345586 24700732830581730)) (.seq (.w4 34976893114811363 10203770710073814 308400323284768618 108163195960496470) (.w4 304344833634933202 90149414766478526 157277302345376294 304913762334609778))) (.seq (.seq (.w4 210478967606813246 202738534682007414 493700264828874 69601171284632010) (.w4 149682910161510870 69604100564258266 304344833634933202 69639173155261442)) (.seq (.w4 108024296626784745 215542064102180650 80293488072525026 263955764308149470) (.w4 305054976597760426 128146707986973130 289431612068926186 199780169979593698)))) (.seq (.seq (.seq (.w4 286339720875415078 210476244622312126 198374723451295594 105488934611389442) (.w4 251434079465152459 168394795015938426 106893448879742154 10347394506755058)) (.seq (.w4 9926238649651710 43559586274149602 44122553444932970 210480397934598026) (.w4 210899582513779466 108165291942281494 107740883728048074 77476668314818526))) (.seq (.seq (.w4 259316572720005794 12597364594117066 285917040235446274 162063107079477130) (.w4 202735652855027562 9781558245395354 171495052912951590 224688638265759238)) (.seq (.w4 41025950930633514 70375187219214 33707734449062934 211746004658487958) (.seq (.w4 276163260834450418 36107294235495422 36243002144786774 43700340974494074) (.w4 44126122484499682 125898408600732886 143486832353810314 36806394521522326)))))) (.seq (.seq (.seq (.seq (.w4 211746004518508394 104506323403475970 10344503903584546 171495052912951582) (.w4 116075934333474310 170928070037670693 101549582025297982 79876652908086498)) (.seq (.w4 210479384244192474 146337857433570270 297063047342792953 297030732001905445) (.w4 55808850372009674 43983563984012798 44122553444926686 43559586307710354))) (.seq (.seq (.w4 233560405407897482 245241754371036798 247669218441630474 85781829223128677) (.w4 112945916892218642 107879749533113214 214421941044841470 77049783321606)) (.seq (.w4 210903924807240678 202738534778476410 43982168293968822 171495052882019550) (.seq (.w4 297030602208024070 216668857411113314 212022364130575922 198374723450902366) (.w4 172615888895383567 128010325656667706 121389835472014898 201471871604296778))))) (.seq (.seq (.seq (.w4 216706983802640398 12596728930572945 96939394182881314 165296787832373997) (.w4 101965974768652986 45671932853160126 117448374185828914 132368759768813402)) (.seq (.w4 274511767514714138 36246219101247438 77049783321466 288307576307649510) (.w4 245241256164005738 10344512686064086 104497896498200854 43841069894534706))) (.seq (.seq (.w4 43559586307710354 171491891784652682 22311256933373446 212837099180986654) (.w4 55949712225011942 126315798069053594 204846792406011214 223851773657290342)) (.seq (.w4 171491891785046030 10206657185650182 10063046106611994 33959532349688266) (.seq (.w4 36241000825424890 149401569115309010 16540196284075478 210901549652445642) (.w4 211746004603573754 10347506261234442 139967604866714059 9925293657756018))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217478777537233174 86914266226165998 123084401899406642 201753342289185870) (.w4 106896558610386734 10206657107790850 154467984605675798 266209131942317578)) (.seq (.w4 279577711513109142 281518286353796098 266209930764947614 84767277448498178) (.w4 85500989931455978 150241561738938602 281552533297893098 43983065902552702))) (.seq (.seq (.w4 171495052882019550 46802487456667142 134338113919714578 43841069846169526) (.w4 198374723450509194 217478786390624566 290553972992968942 125048993085065638)) (.seq (.w4 137014101937297098 16537778300848438 106896558610390414 105488934523440090) (.w4 9922304411508682 266242834402836758 49611831046773089 169097434477693082)))) (.seq (.seq (.seq (.w4 162907274296496202 142221977270027502 171495052796303242 104500804282553862) (.w4 10063028926873890 120022017207768986 270146560333382481 352807968244570)) (.seq (.w4 197953713645224726 211605267127145982 24143932122172402 50596233146335234) (.w4 108022557158611034 221312090708316054 211746004499896430 9925182040509426))) (.seq (.seq (.w4 16536961981546774 257479237127280751 98449126642752286 147143661929175754) (.w4 211461321306607330 9925212107249538 209634877678747926 45676587629649670)) (.seq (.w4 69455464556594482 228630453079281559 312795997871610006 61156926247996378) (.seq (.w4 209489106520573970 219768303508461386 29206299670678454 202591917291798822) (.w4 75508701246065478 210479384244454626 266208620868473610 77447205956684234)))))) (.seq (.seq (.seq (.seq (.w4 129130869713475734 209770654600992990 104500885885618598 53973331452297506) (.w4 279435638233171658 235527406045304942 9781571147992038 58057312954155290)) (.seq (.w4 43841069870287630 198374723450509194 286333111103851858 245660286160504523) (.w4 85786772730746810 245521038901445906 220044929312165602 101549285680815878))) (.seq (.seq (.w4 53975320066852790 49611667670108942 210479384244454626 108160017718514442) (.w4 10206657017222782 107175258857605578 9781571368715070 216496157984358682)) (.seq (.w4 298998144862062870 85780841381960930 128567361497932506 201753337991859294) (.seq (.w4 46796608816974943 69177743407647030 43700315201930618 78327329368508010) (.w4 201894079774264414 94226266482248654 310264660302038646 111959324206236978))))) (.seq (.seq (.seq (.w4 202738775203188106 111435170802898534 81847974220601353 55810353421157602) (.w4 119559114432775734 210481772317445558 290312411128206978 282110071464986921)) (.seq (.w4 82966177674633282 46833051583714946 31315197350578881 23714947805806594) (.w4 254981529124542330 121108476391400121 234688620306308174 198376205209375502))) (.seq (.seq (.w4 106752668616824670 104500804370500610 88178519717118242 29206299563065814) (.w4 9922291438919054 46798948526432202 306178587184139618 88175697929641358)) (.seq (.w4 105486048304109406 9922304411508682 212357223907606 257198788647917414) (.seq (.w4 162206417304752330 29907666733340522 31877936641416702 22307542612377618) (.w4 170794006804628130 55804980622595942 43841074135893226 196319114))))))))
def a23 : List (Nat × Nat) := [(248,38387638032861518600085551),(2034,507607405894566432128937500719),(261,2596457948735790419400863175270445),(1039,2810217880718422816272424718643518977239228446),(2110,1020139064493251303135014789265),(1759,189338818361212790968782207460363380549581843800334364),(688,479138842585071082634161480181092995932194),(954,2698671956886972304750570085610480192855457820),(207,2596460427638220432695479714955292),(997,50059107449795113795835725048148697660861027057680),(2062,1373270919132663599250119429375883928495398130048020185104),(332,42373341332036532850961174567006118026),(1811,174243515654612895989991350369828382982155),(626,4158319869087808596654339557548065),(1497,194369655853135777777410651962685731623076859816824910557987345282370007929897363101251659030663063798976949168192776017829325246114906518028312)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 127582993529378661 210478113044369270 211041909139642218 107599043462371194) (.w4 9925182130949122 198651271913341206 289429949967439442 301114305414370862)) (.seq (.w4 210792264247875614 21322835479298661 145178576902884310 216387180575661542) (.w4 45671924419075606 265787129897877862 43983065789827366 80293702862309950))) (.seq (.seq (.w4 212028214050358494 171495091536205662 198657151902616538 217231618441156178) (.w4 211323392707993634 46798926879754550 210758015988075950 10346896393445742)) (.seq (.w4 104497896498200854 286333720841492318 78744168842428711 166007476067832474) (.w4 139122247910753806 20198718099069871 106897662344891042 247103085929108206)))) (.seq (.seq (.seq (.w4 139120401036024749 18374906308036234 1759439803187598 247067832695982994) (.w4 168393128539914994 106755430330735802 12596497209955966 162065666879987746)) (.seq (.w4 43841069894534706 43278102756002146 44404037000955842 266347043225930070) (.w4 212022355540379870 106896545725877798 253787095485846282 32027353211570298))) (.seq (.seq (.w4 16116240017326714 198374255372599654 24563899516786550 249358081102778422) (.w4 270148690637161329 218926077441149622 139121625254005250 211605267115087354)) (.seq (.w4 34411271560039350 43983564016257806 43701427776324830 170506729367602390) (.seq (.w4 170646423117439098 137433492461126850 5559394943697654 304629899436425218) (.w4 210480397966836170 286330735999390474 127443849607580658 283903582270721026)))))) (.seq (.seq (.seq (.seq (.w4 14010919923551114 23151370812457714 146015893667384210 42862693588731922) (.w4 95915035809875142 14144931604007266 43418848750141686 43558254805191966)) (.seq (.w4 285917040477799630 127442560986978186 106896558674743806 106752668616824318) (.w4 10352943693761538 198374723450510138 25966674482205183 266491203861285030))) (.seq (.seq (.w4 212874850873051986 101544535435058578 43981798979215918 43841057060884766) (.w4 156858401174528722 108022123429040278 32722584915220738 16545943036166158)) (.seq (.w4 210480397966836938 211182650838161258 198374723451688826 10352943605812186) (.w4 199922397759050239 210473405897187818 32724766921659906 149429336362254350)))) (.seq (.seq (.seq (.w4 149397815453228865 279579966282339966 199886978284850178 205269434473325142) (.w4 493579928278726 211182650778526154 10352943693761538 63934564417869718)) (.seq (.w4 109285732848830514 85360102122523114 80300059423738270 231167417218830710) (.w4 202738534843488806 279579966282337206 99576332385848322 43983563990043118))) (.seq (.seq (.w4 171495052882019550 83639345955018246 308992409327704778 11189117960526622) (.w4 137430172703457282 286333703844864586 99574077412278566 16120912825746658)) (.seq (.w4 105489454252888838 289427029398328074 198372790705131890 59046649023141750) (.seq (.w4 69491254488007954 309552915238945525 166431007076319786 77900517076177566) (.w4 289429902719912114 211323392622662002 8481751981165526 70538403454854))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77343953609231298 139963485927183046 245101708378965942 223566720884476882) (.w4 109283972026145606 118993930881276006 171352687608668194 16120535022769990)) (.seq (.w4 107600258925530078 162059533619497946 149401582100881162 43983564002233102) (.w4 43278102745384158 198374723450509194 162908210731190627 84552991885035874))) (.seq (.seq (.w4 123078221418930241 71367613290034 210482201830162446 110837036486301186) (.w4 211322576493158882 298971087658620422 44544757334743990 76351756079793714)) (.seq (.w4 46763078938990210 90151935891048070 123084023894841166 70800420439346) (.w4 126453357010034602 45678791918422806 211182650934627710 286338952209438338)))) (.seq (.seq (.seq (.w4 149396758939768414 16123756156485990 124769837380211470 212449421468834318) (.w4 84513177628643838 222022850965244930 201612608994615922 26538351932514931)) (.seq (.w4 70632909510654 126453357254869198 83672192877929074 212587156605567718) (.w4 12596497265790030 171633174657309198 149395423208085194 211320600977940234))) (.seq (.seq (.w4 202738534682004442 162065701103935434 221310450043099031 279439087194413854) (.w4 27522861349673510 36807047532576770 286333639325584370 36102462438183422)) (.seq (.w4 99575073890965370 212022364130577222 225256451296662286 493579804541970) (.seq (.w4 10350688687432138 210479362913408882 256889629536621322 356136640643970) (.w4 74239873436420458 89306618888652570 107174047751932318 150240595490838954)))))) (.seq (.seq (.seq (.seq (.w4 64536666100142242 43841069879331310 196405197441275786 225253646600574514) (.w4 34692909752189950 16545942748988322 210477859688088778 211323783548573178)) (.seq (.w4 198374723451688826 202594915269282802 10352943603324546 139831308374413823) (.w4 105484055621214566 108161958939658474 302199880964577130 251994946210439290))) (.seq (.seq (.w4 89299888492976690 171209759565875562 85219278710965442 86626739474729742) (.w4 231162662580718282 128141867744565798 210901549575639786 202738534682006282)) (.seq (.w4 199501452099652534 289435383116008454 211323392672863790 40743509359497747) (.seq (.w4 257198788635722762 257239406316686362 168533866028270173 21606814437286138) (.w4 139268929515232370 198657418199243722 289427029389678162 170791391197337134))))) (.seq (.seq (.seq (.w4 36489804947068778 108017210075447306 78323524230783402 211746004699782330) (.w4 43841069894534346 43559586307710354 84093954516388830 127585003603428586)) (.seq (.w4 198374723450509162 227615600616085118 258751015586693326 286333677901775506) (.w4 12596510053826854 55808863212347426 127585003603166434 170790996035311454))) (.seq (.seq (.w4 162764221841480846 162065654036633170 31603810354105635 38913921973027642) (.w4 211464121604703310 309377071861798782 77905735581113274 100841492278086274)) (.seq (.w4 29071544947382482 202595864437524602 64531177170605582 69877500891695942) (.seq (.w4 44264506372064498 43701427776324838 171491891786089686 108306699415918086) (.w4 170826549811285546 197953713479947785 21289812695913998 184910458))))))))
def a24 : List (Nat × Nat) := [(73,507607405894431310945439834145),(418,10304095504548829751449875752657020),(493,50059107451156243263519478901891488597950807277584),(709,23386847523349925886227133720350869487470072791068),(332,5172527018070865822028646694658186),(2204,42540468506032815396853254696201248913),(1151,507607405894507885333781684271),(1156,507607405894498878134526943279),(1827,2596457951153752811152157819920429),(1838,23112291896112965913994415854274550178362472013872),(840,4178683985758138817880450778275887),(206,933445479822633824334276460572),(1213,12806746630109961352068003523810231557741391117325131732746268),(760,181427136716873),(1410,6369137166115874528813087294070826)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 292668819162600117 21609786600524770 71204116300218 146156631401243102) (.w4 127578917833215266 105489183726834178 201190375151698214 199785697587304478)) (.seq (.w4 43142489259053566 216353655149363670 38495977832941950 84797061959719982) (.w4 216388168360724994 199501452287219582 140283057380202058 269306353060348497))) (.seq (.seq (.w4 89307086873234318 71028152272666 106752668653126458 201049590416739330) (.w4 86626889832404566 231164140163373606 99578402482228230 43982434436843894)) (.seq (.w4 171495052882019550 107038695118968326 292523086467891230 78329721748258818) (.w4 106752668670823382 199785697522945026 212022364130580342 147041544875349854)))) (.seq (.seq (.seq (.w4 30048418011874157 38633628112060426 211042299934082118 107600271823017850) (.w4 146900884723668494 27373473797053569 24567619091628034 104077629880471630)) (.seq (.w4 90149609127873002 199501452226922874 86626889832399318 231164140163373606) (.w4 99578402482228230 43841069883263350 140250140759758730 12602132165893262))) (.seq (.seq (.w4 211323392707993634 162064185011016194 147038710303883558 271421332349328869) (.w4 63967913893497346 64532418442891346 85219278701136166 97181879347643618)) (.seq (.w4 235531241287256298 107599043461322634 202738534682004442 108303585415203766) (.seq (.w4 12600955424282654 211323392707993634 201048469285444750 282075626964194890) (.w4 82551661675618034 43989649998677318 99579592202061034 45671112518470418)))))) (.seq (.seq (.seq (.seq (.w4 99856398536349354 121676799385209682 211464542523163450 202735635638065022) (.w4 217234375632423862 198375586812469194 201470664545867638 257200274792322662)) (.seq (.w4 200768162651243722 64536660813124094 201756314256345186 30865820152698474) (.w4 30047473119069066 305056428077417218 211605267127146346 310228531947572210))) (.seq (.seq (.w4 256221838276365138 211883550750737482 198375586812467066 101973549887100790) (.w4 110971520594543698 29907659223532418 86906225840685910 211883550943021974)) (.seq (.w4 107600267527919470 292631076081178126 71204116302818 123216420804305374) (.w4 210476626836261286 289426960749500034 16543103959897646 257200274792321538)))) (.seq (.seq (.seq (.w4 200768162651243722 42292273694085630 23714947560047350 82409648602686162) (.w4 201190374974357862 198374435677741090 201083653657532278 34552172261868541)) (.seq (.w4 38774374190481422 73965296256091206 85360037693032938 216388065483362846) (.w4 211605267115218426 199501452190750594 97180552303941194 163185807302235727))) (.seq (.seq (.w4 89307086873234318 161356254113498906 85219278710969934 86626739474729742) (.w4 231162662580718282 201047314096527910 162764221705818626 201187544783593506)) (.seq (.w4 10349151234758190 171495078650388426 202738534680696326 107741227350592438) (.seq (.w4 55809842536193978 43839729811129210 45671636598595518 146022894555828566) (.w4 9781365072400242 210898315323179290 245243811670854642 42719881631962974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10381183172773139 296893001005992805 139127333192272406 45810960981229862) (.w4 55805452918129518 43981420851304526 78187832085494 289436117539292382)) (.seq (.w4 127442561169432510 4856441962306002 210896520300789774 211323783548573574) (.w4 106752668617086842 210480398082575362 42717158647730954 279015349910799635))) (.seq (.seq (.w4 354453102593206 27798830282382430 284509613871272374 35545057098269134) (.w4 109001874087287558 42717158561090546 133067598164722366 10207073573470494)) (.seq (.w4 284788756849958858 211041908997821106 71324559021938 49617448771198910) (.w4 127444266114811106 210479349944615014 239297606700962570 218922229150974582)))) (.seq (.seq (.seq (.w4 170646822690162190 43981420793241502 289427042128035842 168393803026472894) (.w4 146019205178921302 10062840049110898 104497896498200854 286333720938092394)) (.seq (.w4 198374723450510138 284818885798986942 214699906873236261 106188228338718686) (.w4 45817351771721782 104077075640289006 52715730683367282 43981790218491982))) (.seq (.seq (.w4 107735236705060534 43841048563747818 310402631580850966 156153382456074274) (.w4 32722585098194470 304354243874586762 42714581525143454 198235218521298794)) (.seq (.w4 106755838302689138 245243811758803970 42755066004051806 258050558170826829) (.seq (.w4 45812373938964658 146019205341060458 210903658363031410 55805659209078398) (.w4 43841069854034018 84092004395976642 210479384244716778 275459805404140298)))))) (.seq (.seq (.seq (.seq (.w4 63404224986941342 276346431614294094 45812373938970298 118716141039325250) (.w4 245238288430995306 43841069851936594 212022346950182570 118753309715928926)) (.seq (.w4 36244037157593021 108023695476065766 78328497796487130 211746004518508394) (.w4 202594915269282802 43980763620510618 84091978625385694 301536539210613994))) (.seq (.seq (.w4 210478967751514938 68618603243149275 266066208218617486 285770740926973706) (.w4 35965302470544378 76068614637290498 112945788188820762 301536625201057498)) (.seq (.w4 60025893861133614 43419527401769454 212022364129920226 108163221776308074) (.w4 245243811668235906 42719881631962974 9781558245395354 28508061332635934)))) (.seq (.seq (.seq (.w4 31315197352155394 34833548453387391 33152360970257158 256634812189049750) (.w4 57353737094237166 57782181525134918 55522298553763942 76071002837288506)) (.seq (.w4 123782372781654486 201891816298450298 109003914370815586 211182650935023110) (.w4 42722565927540598 9781558333213646 36241194155415139 108017643867148042))) (.seq (.seq (.w4 210897516680387562 212731175624313822 245241256282101710 210479384244192474) (.w4 273776143864369930 129550260417791502 43419209721908954 238911088535210102)) (.seq (.w4 210901596779252206 286333639325718142 198374723450510138 104505335387717918) (.seq (.w4 29206299552055586 42714126225315426 74803334488426991 76071002695337530) (.w4 119841873431569114 201891305150549414 201609181708359270 201641939245400350))))))))
def a25 : List (Nat × Nat) := [(1537,9614444051052819495545390513758298),(1043,41210570955492145420357444023357800478),(2124,41543121516689102355026653512685740170),(1844,20279762637177415593156686252125822074854758924317),(2034,61963794664847572136894511),(73,1020129090191093644846106288268),(303,4178683982734532794096734941225007),(843,190084184051270840889311966934930458236323710491623440),(1823,85737802186075809592714967796666466338),(1432,10345920446206576985263450792802538921980880293117313669144592)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 286336856076916321 6512354856993982 103654962036408882 77899868450525850) (.w4 139127436183406062 30759467099818986 218926077384000366 107738152967537530)) (.seq (.w4 285914308833509378 279579786164903970 211182650935940970 107600267527919478) (.seq (.w4 245243811668364290 493579793663166 92677339135549898 266347034635733830) (.w4 212022355540379870 198374723354040158 78328497796448455 210895480773052595)))) (.seq (.seq (.w4 197531088795539334 106469308181550575 107178278263264750 31314093332176790) (.seq (.w4 23011814291085814 24566888712178870 156861132812390338 35965302470546994) (.w4 109001397347484674 211464521036928874 108160017633974146 245243811668235902))) (.seq (.w4 32721841856775358 106336460319687698 84091987215583058 210479384244716778) (.seq (.w4 167514808965600010 170505844442464822 98453619326258186 292101599906302958) (.w4 107735503002212430 199920374681108482 156153451258912702 211182650935025418))))) (.seq (.seq (.seq (.w4 107600271823017850 245243811668364290 304344833631257790 101544926177070030) (.w4 79876652908086498 210479384244192474 65941567210589150 225253642236758855)) (.seq (.w4 65938612128777214 211746004603573754 34700529088662530 106336460319687698) (.seq (.w4 16543529163064283 36663174544690622 106336460319687586 108163204584118122) (.w4 17381743404157903 27800720020144138 53277821895908518 39624283893467518)))) (.seq (.seq (.w4 105342699409312758 43841069854033458 139122196409291094 264938629042995482) (.seq (.w4 210898426991939638 44122553444932410 198374723450509194 96343165811136126) (.w4 85788568026814542 264943529561360522 139123463391741206 9922291438652702))) (.seq (.w4 108163195906883874 55809898302215806 210479384244454626 238589473968034570) (.seq (.w4 108865315667252874 313358698743136718 107743483292747226 7110423606134038) (.w4 285770749412969366 30760575334419742 314063524537500526 70504064814962)))))) (.seq (.seq (.seq (.seq (.w4 289435370050879858 210903658398421682 211605267127408518 105486048304106482) (.w4 106328476203425738 53975427427271890 212022364130575682 47399403119777630)) (.seq (.w4 79708184321169 285908931307963010 210899913198870562 245241535434397558) (.seq (.w4 168996593058781022 165296882318645605 106753424489652486 13018907300110599) (.w4 165337813523570722 117447528966724701 297458051299742114 78747669297173126)))) (.seq (.seq (.w4 45951153069165526 203582517304394067 191197648396948718 190212524632904974) (.seq (.w4 188945908711494954 187820030278571330 186834893628970322 185709028080817522) (.w4 185146099601446282 184864646122771874 183738763371812274 184160980130666470))) (.seq (.w4 13018662442177618 102532931772025874 262976872736426874 181908772135443942) (.seq (.w4 180360604086506534 178530965196706810 176560580228486086 174871678826910606) (.w4 173042031346914138 45950852385674030 172197576387139066 171917252424700698))))) (.seq (.seq (.seq (.w4 192183085691374554 210900832262624898 55803928372778414 43841069854034798) (.seq (.w4 43559586307710354 177267699285298142 108024747538841670 32580739292797006) (.w4 189926239115871290 44122553444933046 212730595803862922 633514387379038))) (.seq (.w4 198235197133095846 233560409799858038 245241256330726374 233595100213876574) (.seq (.w4 23714664093393401 289468278252970018 289430864825618457 30619124833916442) (.w4 256635911884835822 210903851526587398 108160043500771194 171495052912959434)))) (.seq (.seq (.w4 10206656934385158 168955661869842714 168991842764260674 15699679668666465) (.seq (.w4 22597044862648426 196405197425017506 211323774931375606 47358669589253046) (.w4 35926464063537442 197948327525024710 211781197577917954 45812399710084709))) (.seq (.w4 135463816204061362 285912994480721078 107737302754721794 105483638827849806) (.seq (.w4 10203770710065438 202594915366275994 245243811668235906 43841069851935934) (.w4 198374723450509194 52671510793486806 724797817474 0)))))))
def a26 : List (Nat × Nat) := [(556,27521670770460057694121310541010820359024552160165962206675070),(1403,10921400325523168952355),(755,34231779248468873231016502840959442991),(336,280426735096357155335938366072850789965871),(487,990414901954258824798846197900),(2056,309519468118242627793570881570),(1504,85740074090778338947425955931245379628),(117,280426735096357155335938298505661702856737),(168,21270183516038758526973664981571461152)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 33 then (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x27f64fe89fc93f827ee4fd89fa93f427e64fc89f893f027de4fb89f693ec27d642887368dd7190231fc63c8c3917622e5c5ba8aab150a29ac5350a6412ba236c45408480fb81bc037306cd0d821944318862e0b3a15b029f05380a1411ec23c0472088a10f420583c8058a0a980fc0197028a050409d8019 else 0x287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc) else (if page < 3 then 0x28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c else 0x297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c)) else (if page < 6 then (if page < 5 then 0x29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc else 0x2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a8895102a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc) else (if page < 7 then 0x2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa895502a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c else 0x2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac895902b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc else 0x2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc) else (if page < 11 then 0x2cf659e8b3c96782cee59d8b3a96742ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c else 0x2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c)) else (if page < 14 then (if page < 13 then 0x2df65be8b7c96f82dee5bd8b7a96f42de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc else 0x2e765ce8b9c97382e6e5cd8b9a97342e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc) else (if page < 15 then 0x2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c else 0x2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc else 0x307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049808300e6018c02980430066008c0098002ffe5ff8bfe97fc) else (if page < 19 then 0x30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840307e60f8c1e983c else 0x317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d1899312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c40988030fe61f8c3e987c)) else (if page < 22 then (if page < 21 then 0x31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd else 0x327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd) else (if page < 23 then 0x32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d else 0x337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd else 0x347868ecd1d1a39347068dcd1b1a35346868ccd191a31346068bcd171a2d345868acd151a293450689cd131a253448688cd111a213440687cd0f1a1d3438686cd0d1a193430685cd0b1a153428684cd091a113420683cd071a0d3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd) else (if page < 27 then 0x34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a6534c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd291a5134a0693cd271a4d3498692cd251a493490691cd231a453488690cd211a41348068fcd1f1a3d else 0x35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a9935306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d)) else (if page < 30 then (if page < 29 then 0x35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd else 0x36786cecd9d1b3936706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd) else (if page < 31 then 0x36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b86d6cdad1b5936b06d5cdab1b5536a86d4cda91b5136a06d3cda71b4d36986d2cda51b4936906d1cda31b4536886d0cda11b4136806cfcd9f1b3d else (if page < 32 then 0x37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d else 0x37fa6ff0dfd9bfa37f26fe0dfb9bf637ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd)))))) else (if page < 49 then (if page < 41 then (if page < 37 then (if page < 35 then (if page < 34 then 0x387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe else 0x38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e) else (if page < 36 then 0x397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f else 0x39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf)) else (if page < 39 then (if page < 38 then 0x3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff else 0x3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f) else (if page < 40 then 0x3b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f else 0x3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7794ef21de33bc47784ef01ddf3bbc7774eee1ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee41dc73b8c7714ee21dc33b847704ee01dbf))) else (if page < 45 then (if page < 43 then (if page < 42 then 0x3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4c7894f121e233c447884f101e1f3c3c7874f0e1e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff else 0x3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f321e633cc47984f301e5f3cbc7974f2e1e5b3cb47964f2c1e573cac7954f2a1e533ca47944f281e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c847904f201e3f) else (if page < 44 then 0x3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f else 0x3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed33da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf)) else (if page < 47 then (if page < 46 then 0x3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f133e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff else 0x3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f533ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f) else (if page < 48 then 0x3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f933f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f else 0x3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd33fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf)))) else (if page < 57 then (if page < 53 then (if page < 51 then (if page < 50 then 0x407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a201340248045008200f401c8035006200b401480250042007400c80150022003400480050001fff else 0x40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f) else (if page < 52 then 0x417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f else 0x420083fd07f20fd41f883ed07d20f941f083dd07b20f541e883cd07820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf)) else (if page < 55 then (if page < 54 then 0x428084fd09f213d427884ed09d2139427084dd09b2135426884cd0992131426084bd097212d425884ad09521294250849d09321254248848d09121214240847d08f211d4238846d08d21194230845d08b21154228844d08921114220843d087210d4218842d08521094210841d08321054208840d0812101 else 0x430085fd0bf217d42f885ed0bd217942f085dd0bb217542e885cd0b9217142e085bd0b7216d42d885ad0b5216942d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a9215142a0853d0a7214d4298852d0a521494290851d0a321454288850d0a12141) else (if page < 56 then 0x438086fd0df21bd437886ed0dd21b9437086dd0db21b5436886cd0d921b1436086bd0d721ad435886ad0d521a94350869d0d321a54348868d0d121a14340867d0cf219d4338866d0cd21994330865d0cb21954328864d0c921914320863d0c7218d4318862d0c521894310861d0c321854308860d0c12181 else 0x440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e887cd0f921f143e087bd0f721ed43d887ad0f521e943d0879d0f321e543c8878d0f121e143c0877d0ef21dd43b8876d0ed21d943b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e121c1))) else (if page < 61 then (if page < 59 then (if page < 58 then 0x448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b22154428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201 else 0x450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b225544a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241) else (if page < 60 then 0x45808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b229545288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281 else 0x460a8c11181a30246028c0117f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b99172a2e445c68b89170a2e045be8b7916ea2dc45b48b6516c22d745ac8b5516a22d345a28b41167a2ce45988b2d16522c945908b1d16322c545888b0d16122c1)) else (if page < 63 then (if page < 62 then 0x46ac8d551a9a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246808cf519e233b46748ce519ba33646688ccd198a330465e8cb9196a32c46548ca51942326464a8c91191a32246428c8118fa31e463a8c7118da31a46328c5918aa31446268c49188a310461e8c39186a30c46128c21183a306 else 0x5956aa093852ad648b8a15123e2cc655deab09328a47d58f4afd11cba39647268e451c7a38d47168e251c3a386470a8e111c1a38247028e011bf237c46f68de51bc237746ec8dd51ba237346e48dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36046bc8d751ae235b46b48d651ac2357) else (if page < 64 then 0x4ae69a892e22a1c5782974d536a5e94ca6991540aa7ea4b0092f13f32ca04c7eb2755bf2569542aaf7552ba7174ceaa8252d9a9c85578ae455d224f94e30b19932a25124fe2aa155bea6d94ea69ef15f0240d5754a0bd550aa0255dc98f142fa69f4fea938d63da6c74b6aa2695e9abdf5714a97155aa71c else (if page < 65 then 0x4b9aa6e9313aba55386a9852d5277c584a903140b2c1f4cf49ac561eabf8578491a952c24fa4bca92c92a2ac1e549e91992a5262557e0ace12c9ac3948a0ad75306a8084b5aab79506a5c655daafed327a5e74c46b0cd4d6a9fc4f9aa71d5c4a4e054a490d163cab54518ea951630a66858d4a285303256f else 0x1252a47253bab0152f2254d4de0a5e1314ab1c4e9094b12232bef5662b12540829fe4dea932d595ac994a929b092f5259f5620b02d3f124cc4f6e9ab561da80c4a0493d53f7a55e482cac253a4a6fd)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<9213 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-9213)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 42, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4202) : wantedMask i=outRhs i := by
  by_cases he0_33 : i<2112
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
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := outPg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
  · by_cases he33_49 : i<3136
    · by_cases he33_41 : i<2624
      · by_cases he33_37 : i<2368
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := outPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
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
        · by_cases he37_39 : i<2496
          · by_cases he37_38 : i<2432
            · have h := outPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
      · by_cases he41_45 : i<2880
        · by_cases he41_43 : i<2752
          · by_cases he41_42 : i<2688
            · have h := outPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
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
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := outPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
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
    · by_cases he49_57 : i<3648
      · by_cases he49_53 : i<3392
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
            · have h := outPg56 ⟨i-3584,by omega⟩
              rw [show 3584+(i-3584)=i by omega] at h
              exact h
      · by_cases he57_61 : i<3904
        · by_cases he57_59 : i<3776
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
            · have h := outPg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
        · by_cases he61_63 : i<4032
          · by_cases he61_62 : i<3968
            · have h := outPg61 ⟨i-3904,by omega⟩
              rw [show 3904+(i-3904)=i by omega] at h
              exact h
            · have h := outPg62 ⟨i-3968,by omega⟩
              rw [show 3968+(i-3968)=i by omega] at h
              exact h
          · by_cases he63_64 : i<4096
            · have h := outPg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · by_cases he64_65 : i<4160
              · have h := outPg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
              · have h := outPg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2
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
