import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x410103040810104000ff03c00eb03a00e603700da03640d8035c0d603540d403440cf03380cd03200c503000be02bc0ae029c0a5028409a02540930248091024008d022c08a022408101bc06d01b006a019c05701500490118044010803f00f003b00ac024006c01a00640180058014 else (if page < 2 then 0x828203080820108001f907e01f707d81f507d01ef07b41ec07ac1ea07a01e707941e307801de073c1a6068c1a20660197063818d062c18505e016c05a4164057815c05341450510142050414004fc13e04f413b04e413704d012e04b412c04a41270490123043410b04281090420106 else 0xb302cb0b282c90b202c70b182c50b102b50ac82af0ab82ac0aa02a60a942a30a8829f0a7829d0a602970a582940a4c27909e027709c026f09b826d09ac26a09a4268099c26609902630988261097825b0964258094c252093823a08e023708bc221088021c086c218085c211083020b)) else (if page < 4 then 0xecc3b20ec03ac0ea839e0e683990e543940e2c38a0e243880e1c3860de43760dd43700db836d0db036b0d3834d0cfc33e0cf43310ca43270c943240c583140c4c3050c103030c083010c002fe0bf42fc0bec2f90be02f70bd82f00bbc2ed0bac2e70b982df0b642d50b482d00b382cd else (if page < 5 then 0x1260494124c48e122048311f447c11ec47911e047611d047211b44621164458113c44c1128448110c44210f043810d443310c842d10b042b107041b105840d102c40a10244080ff03fb0fe43f70fd83f50fc83f00f983e30f603d70f583d50f403cb0f203c70f043b90ee03b70ed83b4 else 0x14e453814dc5231488521148051f147851d147051b1464518145c5161454513144850f143450c142c50a1424507141850514104f913b84ed13b04eb13a84e913a04e713904e313884cc13244c213044c012f84bd12ec4ba12e44b812dc4b512d04b312c84b012bc4ac12a04a6128449b))) else (if page < 9 then (if page < 7 then 0x17fc5fe17ec5f917e05f417cc5f217ac5e717785dd17545d217445cf17345c817105c216ec5b616d45b416cc5b216c45ad16b05aa16a45a81678597164058f1614583160858015fc57d15f057815b056a159c5651584560157855d153c54d1528546150454014fc53e14f453c14ec53a else (if page < 8 then 0x1ac46ab1a9c6a61a906a31a7869a1a546921a386891a2068519f067419cc67219c066e19ac6681994663198465f197865d197065b1968658195c65619506531948651193864c192c64a19206461910643190864118ec63818d463418cc63218c463018bc62e189c61a186460d1804600 else 0x1e047701db876a1d9c7661d8475f1d747591d5474b1d187441d0c7411cf87261c947241c8c7221c8471a1c647181c5c7161c547141c4c7121c4470c1c287091c086f21bc06ef1bb86ed1bb06e81b9c6e61b946e41b8c6d91b606d71b506d21b446cc1b186bc1aec6ba1ae46b81adc6b2)) else (if page < 10 then 0x20a8828209c82620948242084820207881d206880720188021ffc7fd1ff07fb1fe87f91fe07f71fd87f51fd07f31fc47ef1fb07e61f907dc1f687d91f5c7d31f447d01f347ca1f207c61f147c41f0c7be1ef47bb1ee87b91e787971e587951e5078f1e3878d1e287891e207851e10782 else (if page < 11 then 0x2464918245c916244c912241890523ec8fa23e48f123c08ef23b48ea23a48e4238c8da235c8d523508d323388cb22ec8b622b48ab22a88a922a089922608972250893224088c2224888220c882220487221bc862218085f215c8562154851214084f2120846211483720d883520d082b else 0x27509d227409cf27089c126f09ba26e49b626d49b026a89a9268099f267899d267099b2668998265c9962654994264c97c25ec97325c897125c096f25b896d25ac96a2598964257495c256c9592560956254c951254094f253493f24f893d24e092f24b892d24b092b24a891d246c91a)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x296ca5a2964a582944a50293ca4e2934a4c292ca462914a432908a412900a3f28f4a3c28eca3a28e4a3828dca3628d4a3428c8a3128c0a2f28b8a2c28a4a28289ca24286ca122844a0f2838a0d2830a0a281ca0628009f427c09ed27b09eb27909e227849de27749db27609d727589d5 else (if page < 14 then 0x2c74b1b2c68b132c40b0e2c2cb092c14b032bfcafd2bccaf12b38ac52af4abb2a3ca8e2a34a8c2a2ca8a2a24a872a18a852a10a832a08a812a00a7f29f8a7d29f0a7b29e8a7929dca7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a4a68299ca662990a632988a612980a5f2978a5c else 0x3d84f5d3d6cf583d4cf073c0cf023be4ef83bd0ef23bc4eec3ba4ee73b70eda3770ddb3768dd73758dc636f4db836ccdad368cd7435ccd7235bcd6e3578d54353cd493510d3a3454d053410d0033fccf633d4cf133bccee33a4ce63390cdb32b4ca52cc4b302cbcb2c2cacb222c84b20)) else (if page < 16 then 0x41d1058415d056413d04e4135044410d04240fd03e40f503c40ed0384065018405d014404500540110003ffcff63fd4ff43fc4fef3fb8fe93f78fda3f64fd03f3cfcb3f24fc83f0cfc03ef8fb23eb8fad3e90fa33e7cf9d3e70f963e40f7f3df8f7d3de8f793dc0f6f3db8f6b3da4f68 else (if page < 17 then 0x45fd17d45d517045b916345851604561152454514f452513544d113344b512844991244471119445d114443510c442910643fd0fe43d50f343c90ee43990e4433d0cd43190c5430d0c142f10ba42d50b442cd0b042bd0ae42ad0aa42a50a742950a1421908541f907d41f107941e1077 else 0x4b192c44ae52b74ad12b24a9d2a54a8d2a24a6d2984a5928d4a2d2864a1127c49e927249c1269498525f4961257494124e4919244490924148ed23948e1226488521f4865214484520f482120047f91f047b91e247851df47611d347451c747151b946dd1a9469d19b466518d462d180))) else (if page < 21 then (if page < 19 then 0x50214075019405500d40250054004ffd3fe4ff53fc4fe13f44fc93ee4fb13eb4fa53e84f9d3a84e9139c4e4d37d4dc93714da93644d8935c4d593544d213474cfd33b4cd93304cb132b4ca93224c8131f4c793184c593144c293084c192fc4bed2f94bbd2eb4b9d2e54b692d64b512c9 else (if page < 20 then 0x51bd46d51b146a51a146751994655189460517945d517145b5169459515d454514d4525145450513d44e513544c512d44a5125447511544450f943d50f143b50e943650d543450cd43050ad4275095424508d4225085420507d41b5069414504d4125045410503d40d503140b5029409 else 0x5419505541150154014ff53f94fc53d54f353c94eb53954e453894e153754dc53494d0533d4ce53314c8531d4c653154c152fd4bb52e14b552cd4af52ad4a952a14a752994a552914a352894a1528149e527549c526d49a5265498525549352494915209481520147f51dd47651d5474)) else (if page < 22 then 0x56a15a756995a556915a1567d59a56655985659594564d58e563558c561d585560958155fd57e55f157a55e557755d157155c1568559d5665591561558155f557955d557155b554d54b55295485519544550d54254ad52a549d526548151e547551c546d5195449511543d50d5421507 else (if page < 23 then 0x5919644590564058f163958e163358c162e58a9626588561e587561c5869619585d61658516125845610583d60d5829609581160157f95fc57ed5f857dd5f657c95ec57a95e757955e157815dd57715d957595d457495cf57355c857195c556f15bb56e55b656d55b356c95af56b55ab else 0x5b896dd5b716d95b5d6ce5b356cc5b296c95b196c55b096bc5aed6ba5add6b65ac16ae5a9d6a05a7169b5a696955a4d68f5a3568c5a2d68a5a216865a1168359fd67c59e967859dd67359c966f59b966a59a5667598565f597965b59616575959654594d651594164e592d64a5925648))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x5e457865e157825df176e5db17665d917615d7d75b5d597535d4574f5d3174a5d0573e5cf573c5ce572a5ca57265c957245c8d7205c7d71a5c657185c5d7155c4d7115c3d70e5c3170b5c297095c197055c117015c016ff5bf16fa5be16f45bcd6ef5bb56ea5ba56e85b9d6e55b916e3 else (if page < 26 then 0x619185d616d84f6131845610d84060e183760d582d60a58266091820607981d606d8156051813603d80c602580360098015ff57fc5fed7fa5fe17ef5fa97e55f897de5f6d7d95f4d7d05f217c75efd7be5ef17bb5ee57b65ed57b15ec17af5eb97a75e8179f5e7579b5e617975e4d792 else 0x654d95265359476519943650994064f993a64d993464c993164c1927649591d647191a645190f643590b642590864198f963e18f763ad8e963a18e663798dd634d8ce63358cc63298c963198c563098c162fd8bb62e58b662d58b462c58ae62958a362858a0627d89e623988a61b9869)) else (if page < 28 then 0x6841a0f6839a0d6831a0a6809a0067f19fb67dd9f467cd9f267c59ee67b19eb67a99e867959e467799d2673d9c667119c267059c066ed9ba66e59b666b99ac669d9a66665998664d990662d98a6621986661197d65e997265c196f65b596a65a5968659d9666591961657d958655d954 else (if page < 29 then 0x6b3dace6b19ac26b05abf6af9abc6aedab96ae1ab76ad9ab36ab1aab6aa9aa86a95aa46a85a9c6a61a936a39a8c6a2da896a0da7f69f1a7769d9a7569b9a6c69ada69698da626979a5d696da566949a516931a4b6925a4168fda3d68d5a3468c9a2968a1a266895a246889a1e686da16 else 0x6d15b446d05b406cfdb3b6ce9b386cddb366cd5b346ccdb2f6cb9b2d6cb1b2b6ca9b276c89b216c7db1e6c71b1b6c69b196c5db166c51b126c3db0e6c35b0c6c2db086c1db066c11b026c05b006bfdafe6bf5afc6bedaf96be1aee6badae96b99ae56b8dae16b7dadb6b61ad66b49ad0))) else (if page < 33 then (if page < 31 then 0x704dc127035c0c702dc0a7025c087019c056ff9bfd6fedbf96fd9bf26fb9bed6fa1bde6f61bd56f51bc86f1dbbe6ef5bbb6ee9bb76ec9bab6ea5ba86e95b9e6e69b996e61b966e2db8a6e21b866e15b846e0db826e01b7a6dddb766dcdb706dbdb656d91b636d89b606d61b546d49b51 else (if page < 32 then 0x73a9ce57391ce07379cdd7349cd17341cca7315cc17301cbf72f9cbd72edcb972d9cb572b1ca972a1ca37289c9c7269c967255c917235c8a7225c877219c8371f9c7d71edc7771d5c7471cdc7271c5c68719dc60715dc567139c4d7131c4a710dc4070edc3a70ddc2c70a9c1a7065c16 else 0x7605d8075fdd7d75f1d7b75e9d7975ddd7675d5d7475cdd7275c5d6f75b1d6b75a9d6975a1d677599d64758dd627581d5a7559d4f7539d4d752dd457511d4374fdd3c74e9d3874cdd3274c5d3074bdd2d74b1d2b7491d227485d1a7465d187425d077401cfe73e9cf873cdcf273c5cee)) else (if page < 34 then 0x7989e61796de5a7965e577955e54794de50793de4c7929e4878b9e2d78b1e2a7889e1c7849e0b780ddff77f5dde7775dd6774ddd27741dce7729dc67715dc476a1da2767dd9e7675d9c766dd9a7665d977659d957651d927645d8f7639d8d7631d8a7625d88761dd867615d84760dd82 else (if page < 35 then 0x7c9df257c91f227c85f1f7c75f177c55f147c49f117c2df0a7c21f077c19f057c11f037c09f017c01efd7be9ef87bd9ef27bc5eef7bb9eec7badee87b8dee27b85edd7b5ded67b51ecc7b2debd7af1ebb7ae9eb97ad1eb37a8dea17a79e9d7a55e937a3de8979e9e7279a5e687999e63 else 0x7f21fc77f0dfc27efdfbe7ed1fb17ebdfab7ea1fa77e99fa47e8dfa17e81f9f7e75f9b7e5df957e49f8e7e35f8b7e29f897e11f827dfdf767dd5f6f7da5f657d91f637d89f5a7d65f587d49f517d31f497cfdf3c7cedf3a7ce1f377cd9f357ccdf327cc5f307cb9f2d7cb1f2b7ca5f28)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x828609e826a092824208f823a087821a083820207f81e607881de07681d607281c206f81ba06d81b206b81960588156052814604680f603680d203380ca02a808201b806a016805600f801a00580120027fb5fea7fa1fe67f95fe37f85fe07f79fdd7f69fd77f55fd47f49fd17f3dfcb else (if page < 38 then 0x848a11a8462117845a113844a111843e10e843610c842e10a8426108841e104840a10183f20f883de0f683d60f483ca0f183be0ed83b20eb83a60e8839e0e683920e3838a0e183820df837a0dd83720db836a0d983620d7834e0d183260c783160c3830a0c183020b982be0a582920a3 else 0x875a1d587521d387461cf873a1cd87321c9871e1c686fe1bd86f21bb86ea1b886de1b686ce1b286c61af86b61ac86a61a8869e1a686961a4867e17e85ee17785d617485ce163858a15e855a153854614f853a14c8522147851a144850e14184ee13384ca13184be12b84a21278492123)) else (if page < 40 then 0x8a262858a1227f89fa27b89e627889ca27189be26e8992263898a2618966257894e25289322468912243890623b88e223788d223388b622c88aa227888e222888221d885e210883620887f61fc87ee1fa87d21f387c21ef87ba1ec87ae1ea87a61e8879e1e5878e1dd87721d987621d7 else (if page < 41 then 0x8e2e3808dfa37a8dde3758dca36f8db636c8d963638d8a3608d7e35d8d6e3558d4234f8d3a34d8d3234b8d2a3498d1e3448d0e33a8ce63208c7a31d8c5e3118c423018b8e2d78b4e2cc8b2a2c78b122c38afa2bc8aee2ba8ae62b68ace2af8aba2a88a9e2a48a8e2a18a662918a4228b else 0x93b24d9930648991fe47e91f247991e247791da47291c246f91b646a919e460917e452914644d912a449911a445910a43d90c643090a6428909e422905e415904e4129012403900a4018ffe3fd8ff23f88fba3ec8faa3df8f763da8f4a3d18f2a3c78ee63b58ed23b38eca3ab8e9e38e))) else (if page < 45 then (if page < 43 then 0x97425c6970a5bf96fa5bb96ea5b796da5b496ce5b196b65aa969a5a4968a5a0966e59a9662592963e58c962a58195ee57795da57595c256f95b656c95a6567958e55f95725569552552954654f952a548950a54094fa53d94f253b94ea53994da5359476519945a50a94024fa93c64f0 else (if page < 44 then 0x9bb26ea9ba66e89b9e6e59b7e6de9b766dc9b6e6d99b626d69b566d39b4a6d09b3e6ce9b326c79b166c29b026be9af66bc9aee6b79ad66af9ab66ab9aaa6a99a9a6a39a8269f9a7a66f998a661995a654994a64b98b262b98a661b986a60e983260a981e60097fe5ea97925dc97665d5 else 0x9dca7709dbe76d9db276b9daa7699d9e7659d927579d5a7539d4a7519d2e7499d227479d1a73f9cfa7379cc672f9cba72d9cb27289c9e7269c8e7229c8271a9c667139c4670f9c3270b9c267059c127039c0a7009bfa6fd9bf26fb9bea6f99be26f79bd26f39bca6f19bc26ef9bba6ed)) else (if page < 46 then 0x9fd67f39fca7f19fbe7ee9fae7ea9f9e7e49f827df9f7a7dd9f727db9f567d49f4e7d29f467ce9f327c99f1e7c69f127c39f0a7c19efe7be9eee7ba9ee67b19eb67ac9eae7a99ea27a79e967a39e7679c9e6e7979e567909e3e78e9e3678b9e2a7899e1e7859e127839e067799dda773 else (if page < 47 then 0xa12a849a11e846a116844a10e841a0fe83da0ee83aa0e6838a0de836a0d2833a0ca830a0be82ea0b682ca0ae82aa0a6828a09e825a092823a08a81fa07a81da06e81aa05a815a052813a04a811a03a80da03280ba02a809a022807a01a805a0128029ffe7fe9ff67fc9fee7fa9fe27f6 else 0xa40a8fea3a689da26a899a262897a25a895a252893a24a891a23e88ea23688ba22a889a222885a20a881a20287da1f2874a1ce871a1c286fa1ba86da1aa868a19e866a196864a18e861a18285da162857a156853a14a851a13e84b))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<3060 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 64, refAt (2688+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg43 : ∀ i : Fin 64, refAt (2752+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg44 : ∀ i : Fin 64, refAt (2816+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg45 : ∀ i : Fin 64, refAt (2880+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg46 : ∀ i : Fin 64, refAt (2944+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg47 : ∀ i : Fin 52, refAt (3008+i.val)<10499 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<3060) : refAt i<10499 := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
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
        · by_cases he3_4 : i<256
          · have h := inPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := inPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := inPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := inPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := inPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := inPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := inPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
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
        · by_cases he45_46 : i<2944
          · have h := inPg45 ⟨i-2880,by omega⟩
            rw [show 2880+(i-2880)=i by omega] at h
            exact h
          · by_cases he46_47 : i<3008
            · have h := inPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := inPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5445, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<3060) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5445, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119981356781219789 324613604846143806 84103330308891694 275927427350464010) (.w4 211731155199434 169529108827020838 357830242025672078 405966624965987986)) (.seq (.w4 329258985777573839 223290790847783962 121389839744960898 402870279872520958) (.w4 286054496728449770 430449776449232414 124627197055140194 101695928877787786))) (.seq (.seq (.w4 415532603489062546 64248344997867398 54255961864080030 70862963967068158) (.w4 117879227927954970 320957187444125626 38773296311641546 429468471179411458)) (.seq (.w4 271552990271447546 122094944766070130 405962463144780714 312513843545091350) (.w4 123501559230832578 361354395731302578 87893724822964942 67063094764965298)))) (.seq (.seq (.seq (.w4 354028848076360842 357835442931958862 126735111525826914 54255961821353650) (.w4 132093826004101666 430455480402128826 361391074956226502 140817763522649145)) (.seq (.w4 379500293110696278 321235531556401082 430318007105162922 204890987791462278) (.w4 96196687072667433 330813085073083214 286055196431559866 12466295182919118))) (.seq (.seq (.w4 383164050621533714 50889738499198634 121105792246153222 354035539336301966) (.w4 175012412173394858 169531411217067974 415531100408713942 59604007882141574)) (.seq (.w4 405968866590787082 6834810565143830 169809626027994746 36393321640952570) (.seq (.w4 142922383599382139 139967789463449210 120404630268094670 169809625963496962) (.w4 169381542614860538 6873341789151738 6830116946127573 105484386102480222)))))) (.seq (.seq (.seq (.seq (.w4 90996735563990538 125892082123343362 142650125448978874 405970348588995278) (.w4 422990435047288086 142921026239267542 30058202186321102 142496709448379094)) (.seq (.w4 261567651100303546 130252878339182562 97743824242937182 54255961862900662) (.w4 326020064716065566 322642339224947226 125892082098049754 415531035825217978))) (.seq (.seq (.w4 428062410396864470 270814321725615378 53418606584202270 6123264139930874) (.w4 298015997426739406 68619608128430802 121819564128274342 56656702778709046)) (.seq (.w4 303785710536425666 169803909612241658 54115220033187362 90284763130693118) (.w4 54961045121992186 429464047399798294 382744939146448854 405960959904131726)))) (.seq (.seq (.seq (.w4 262133365667376406 10912337249906122 192013706351150562 87197467905295994) (.w4 139965637856535422 142920536880131530 76774604243938942 100136378725370806)) (.seq (.w4 90996735564514842 142639817467823618 306038837543108918 405960994252205958) (.w4 413425548540293043 412299618620222330 27095675497681626 410753807310630434))) (.seq (.seq (.w4 415529029959619278 320956998607741255 276068530231386338 10916494912062142) (.w4 37237746586158090 360219381884159011 201895093365188234 37229337082268014)) (.seq (.w4 142922035702730234 75518773023550918 100136378725369990 77761089467254298) (.seq (.w4 306038837543112662 282367697852379014 139973227239122018 122230571211366062) (.w4 326723683499445626 104920916431670778 386264385612228558 103243727490322398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102671216904704730 54255961871027250 100136361544977406 381894776033314330) (.w4 54537445420902166 53974478283940914 130252878465665186 6838878705626658)) (.seq (.w4 429464120417266318 306038837820467746 195846807906397458 325468397720906470) (.w4 169382749230932986 54397343886287354 54818928992388614 428064768286075426))) (.seq (.seq (.w4 386442347599564126 275359199127739533 71913030492358 169530096665829382) (.w4 6828141265359574 27095941510795222 426087112141516718 382746343600753662)) (.seq (.w4 237355438462012042 415529072949266950 120412618935052902 379500284520499738) (.w4 405969678574104454 74026192382695 325455504396588206 324053699900024494)))) (.seq (.seq (.seq (.w4 339114127495204346 309133009530986990 27102173858041822 142509710106499474) (.w4 169803754703105970 111255289181835986 109848742938217178 100138019402745354)) (.seq (.w4 429464047097415194 53692994716637786 94939116387117670 383308498878268946) (.w4 53974478283935070 142637652826466850 405970348588995278 73959811719802803))) (.seq (.seq (.w4 380912448407016350 292674200741284462 125901449645196198 64248967734429186) (.w4 105484523550345350 90284754540497530 54961045121992186 429464047399798294)) (.seq (.w4 118856483617581694 169381920191350946 121539931981160954 200734985329257746) (.seq (.w4 298021920295562866 24846121666936910 11333033852207846 298059209479620066) (.w4 139970199111804553 75513803722268950 54818928992389254 142932029923209134)))))) (.seq (.seq (.seq (.seq (.w4 54255961864089214 383308498833836918 53974478283935070 306046731704543778) (.w4 241266007585919694 385555904981049470 386260434242316238 418771163454966962)) (.seq (.w4 63404581479058294 109848742938216054 90284754540498058 54961045121992186) (.w4 382748705784923670 120412618935052902 379500284520499738 142637652826459442))) (.seq (.seq (.w4 117880709925638862 221779486487293874 266777841403371805 143060483852537338) (.w4 169390630663690398 266816200029307202 38785768906368277 72462832436194)) (.seq (.w4 293374396365342010 376270769841580922 169523473829270234 117871273996132858) (.w4 117176639957304066 176707226703211794 85648075598402614 56658321791191894)))) (.seq (.seq (.seq (.w4 109849004903308702 142650550591358474 143069864303067330 352059996214597790) (.w4 54537445420903038 53692994716637786 383308499183152674 53974478283935070)) (.seq (.w4 405966624965995042 325468397720872227 415532616364403406 54396815289813090) (.w4 120412618984850950 306046731704798514 385597922932888270 196119487537682429))) (.seq (.seq (.w4 366271042233245646 142509830591417602 221736278952584482 237353982489604018) (.w4 169381241713011326 59604630967099898 54255961856871514 379500275930302982)) (.seq (.w4 97789759267999002 169809711814222005 26816312560561698 286058907533250006) (.seq (.w4 102814398268771766 428062410333825730 379500293110696886 3875463124820898) (.w4 15984083716867150 354028848030089222 97751989039338194 358716118))))))))
def a0 : List (Nat × Nat) := [(3051,75873819140126),(2974,386275982495389223827712237597),(2117,309518863323309438251313651728),(694,109960424718413),(2093,82210534748948645200142347),(2736,2843673073928584356976378134999164639967969311)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 429473126617787073 26823214657285394 306045421733482002 97751989039345542) (.w4 385176427736138050 1901066451362345 235528170409361594 306037343131868146)) (.seq (.w4 105484484892101974 340092143057307586 169802762872497058 58208014687873658) (.w4 121538402624669194 405970391640637762 124630938068233803 415536774174674534))) (.seq (.seq (.w4 340092142794256262 326448230076559255 123500713268554962 306036067467338078) (.w4 59604007882141574 182893960363181578 9218449526825890 11339746601141326)) (.seq (.w4 144866381455240738 117598491761388962 416947889794910130 306037342886363458) (.w4 56930133345373526 212659180210114 169529108827020838 169662025366310286)))) (.seq (.seq (.seq (.w4 428066177035348602 379500293110695542 130393341218958923 306043545064902662) (.w4 122102877639618082 320962646297355178 405962467130025418 136170926776427503)) (.seq (.w4 306037433226437614 320964948685696546 211430660711882 169529108827020838) (.w4 169662025366310286 214135963968319050 322507361514229114 322641510528781762))) (.seq (.seq (.w4 306038837533938394 121108210458504738 121392617824693526 325456269003129118) (.w4 136589883544895674 306046748872347094 54398065452461602 429464047399798278)) (.seq (.w4 340383410430743630 271552990233957082 122094944766070130 416939986926773162) (.seq (.w4 205551063175767022 129552378059624066 14150772908428922 286339600598499798) (.w4 26819912808472286 415531100281447378 54255961864089478 70862963967068158)))))) (.seq (.seq (.seq (.seq (.w4 320955443575457306 340092142786122458 10635020034186978 212658892505542) (.w4 169662768254361126 315155602744085942 129693746881043174 118152856057225574)) (.seq (.w4 235530872178680158 306037343172364474 59604007882141218 182893960410891858) (.w4 121114412106327498 118020059945576270 54396815616978862 323638578667128326))) (.seq (.seq (.w4 185399538310786326 144761552825814454 242711885675171194 144893640185806902) (.w4 323638934922792574 415536773933248074 54255961858191238 340383410660256290)) (.seq (.w4 271552990233957082 122094944766070130 416975171298861994 322641510511878089) (.w4 251715197835611446 59611665882622658 169810167378021302 212066172600622)))) (.seq (.seq (.seq (.w4 169529108827020838 169662025366310286 58208014687873658 416946390682502666) (.w4 405970391640637762 303794412368997059 415527780223889286 375139942592392470)) (.seq (.w4 169390660632645078 221494009602554 169529108827020838 169662025366310286) (.w4 429473126617787978 411028255526070978 11341121179815710 429473509246312954))) (.seq (.seq (.w4 121112895869363658 321237043213051726 135999352533093082 429049995319517626) (.w4 415536773933239646 97755291865395078 405969678647766602 308711286541167307)) (.seq (.w4 385413767376077562 306038837536693982 54398065452461602 429464047399798278) (.seq (.w4 216288427582370 169529108827020838 169662025366310286 223256604104011338) (.w4 14151867965056998 121394822124866870 306038837737103286 10635475141986974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 271552990253351366 169662768254356850 303782686964392914 405969966450543898) (.w4 212876941564030230 406383369559540970 121389852647689694 335879866844515866)) (.seq (.w4 338547633874081022 303791766667463334 306038837533934330 54398065452461602) (.w4 429464047399798278 121114412106327498 340092142801069902 416947902819412674))) (.seq (.seq (.w4 254217421337594586 134900638840984742 120121020815312282 27095567920859478) (.w4 415540497797156650 115059640985300242 124627197106922238 428066164355833138)) (.seq (.w4 54398434472299010 275928952366761478 212659180216826 169529108827020838) (.w4 169662025366310286 405969047287574090 16968588331166998 144893640388979878)))) (.seq (.seq (.seq (.w4 385139899051872030 415536774131822154 54396815273832326 429464047399798278) (.w4 403542288779250394 296045604163750734 130534078465515582 90155424821617146)) (.seq (.w4 101263189186119198 54255961871025782 379500310291090398 321237043455135002) (.w4 340383410589994354 340092142766723802 97754909804662066 290459385099521458))) (.seq (.seq (.w4 118993699123695481 1768210127985358 326725947138048934 76785363325883086) (.w4 118019965415785994 3875463124820898 211430819299330 169529108827020838)) (.seq (.w4 323488744242613646 97751989313931278 405970391640637762 255095792372065351) (.seq (.w4 26107029879983362 306042531310145442 84092953940930082 429472027146126858) (.w4 169810167378028366 321236480715722034 290459380814777050 306037652012605661)))))) (.seq (.seq (.seq (.seq (.w4 195248052959915554 126734904987296802 326729172536856482 144053304375840786) (.w4 415536773890383934 59603990669242246 379500293110696278 169810167378030510)) (.seq (.w4 121112895869354286 321237043213051726 97754909804663510 391473273803615506) (.w4 144617448206543735 123500648687153014 121392622966867894 402167305096593698))) (.seq (.seq (.w4 30049586307468630 144044980709687298 285626932637412214 27095567960047926) (.w4 415536774174150678 211430660711330 6584655321570854 128988517577461581)) (.seq (.w4 195136296753630278 9221700770792126 10907982445477890 109004292261609526) (.seq (.w4 144047742063021314 306046349454551926 320961813254451078 118854490479727322) (.w4 121117332871651390 340383418963928910 54255962165807834 6591871086832162))))) (.seq (.seq (.seq (.w4 427492713007090757 95775187284070306 90152332351703886 54255961869452830) (.w4 320961645570894370 27095593766430154 429464867749695486 290424488441875826)) (.seq (.w4 97754909804667386 326769657095204742 139404418573206073 83248867978579258) (.w4 359375764469912886 50458686803217834 415529008849821938 20485724931426646))) (.seq (.seq (.w4 121112895869355430 169662669557142226 95921938119200790 5988908011203858) (.w4 122657134396118950 221031594978905278 315184712660356122 295066106700832050)) (.seq (.w4 326728025688452262 144890071407595518 118862680965980222 211430531870282) (.seq (.w4 320952909536632358 340373617848552818 97752564750427982 169382749513649434) (.w4 415536773933503186 400011142 0 0))))))))
def a1 : List (Nat × Nat) := [(3051,11359506313876329479707232343531564)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59604007882141613 379500293110697050 315581740809399570 306038837533158178) (.w4 108018777932901922 54116341018985978 54537445420893694 319967459339709219)) (.seq (.w4 342311739996704086 70383813330142 122234225966908502 121395393402049742) (.w4 142925621800408186 139966097558407898 396387503206375694 112944783003815542))) (.seq (.seq (.w4 53834844738497150 90996735869126134 383305582594950658 54255961862901086) (.w4 135319617006283298 121539884622877390 429461444683171314 12464013708471570)) (.seq (.w4 32730599448716226 299326134300508646 309705588602772853 53559953883344450) (.w4 36243663525850658 252560713917306063 67626409766489438 306038837820460706)))) (.seq (.seq (.seq (.w4 85643122243251474 139973214131919670 125891412121161094 73255823703351610) (.w4 429472027146126858 131804332546271870 428062410396864262 11762009893874962)) (.seq (.w4 415532616547107754 39478203609949683 48907786884546574 87761912289631286) (.w4 257629737412267878 125891773119270242 358532232789173746 41448803104659930))) (.seq (.seq (.w4 109848558248725934 54116341324647562 94939116387108350 383305582595474962) (.w4 54255961862901086 135319617006283298 142499668739698210 428062410396864118)) (.seq (.w4 53269498369977363 339111249648881146 113657597352028882 415531409731031006) (.seq (.w4 53692994733149322 53974478283942502 54679411537946390 120412618846045710) (.w4 379500293110696850 97042263159803290 306038837820461010 24847942028995858)))))) (.seq (.seq (.seq (.seq (.w4 319970951145008990 125901294808668382 54255961828296310 306038837547837986) (.w4 429473126656454534 302942604379986143 14148303154512554 320954447173713922)) (.seq (.w4 24847646749170626 320540390794011234 117165687893593994 358532232789170398) (.w4 169664224205145566 112945186695350050 54116341324655230 120412618846045694))) (.seq (.seq (.w4 379500293110696850 415531563996089754 67768697768587182 131812514234706962) (.w4 405966624725086086 113648461994432735 142508821123633118 54255961858190114)) (.seq (.w4 94931110596650774 131812239274870290 388550360541114246 295348973059769557) (.w4 415529025939509966 133491889622788431 11473754188090942 25555027678534550)))) (.seq (.seq (.seq (.w4 53835385767398742 54537445420893686 90990460923225138 17111186264753666) (.w4 52153669880972030 169390673715335138 366176149560304122 22731486287171133)) (.seq (.w4 119567038649011922 345862379808693474 125891773176418270 53835385767405042) (.w4 54537445420893686 90990460923225138 17111186264753666 142509387899273982))) (.seq (.seq (.w4 429464575460583758 405966624725086086 425247381598021799 17108944399708014) (.w4 41459871260148478 397231997187565147 306038837710226114 415529025693876710)) (.seq (.w4 320952815289936923 298724379311545766 118715642960096246 84802044281169642) (.seq (.w4 125891412428132234 169664215658604122 54397085860300578 54537445420893702) (.w4 120412618987874850 415529025679589862 142507880438499206 135330951444113742))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169390630501429166 405510431772844538 169378574581302418 26951750972678650) (.w4 245064914758075850 125891412425778070 85638763852272886 345444527029553842)) (.seq (.w4 142507880438499206 388510202487712078 73255823728512774 429472027146126858) (.w4 428057093181745806 388553410095157966 415527801590721985 341085684934551719))) (.seq (.seq (.w4 380071777223123058 125891433605305534 12040917215815846 67063348155584118) (.w4 54116341019510282 383310230052734462 169390630501420382 53562470687121914)) (.seq (.w4 429461710614638114 267618554534014226 417639254917586294 306038841874525762) (.w4 36243663525840370 265408399568601594 116892317568150977 62569652941425918)))) (.seq (.seq (.seq (.w4 265364805706254698 120404763152810338 53974478249199098 169390630501427746) (.w4 415529068965995002 257623569869505690 121820464945933586 54255962005767922)) (.seq (.w4 87894236178885154 306038837820460706 9359301987380002 305048512459246926) (.w4 180781034161643062 2050488522583210 130264642282135282 111262324109021914))) (.seq (.seq (.w4 382737255342869178 53834844738498438 121530495892784630 429460989060122098) (.w4 315577432965972322 306038837533158182 53835385767407138 54818928974693878)) (.seq (.w4 381892839002933898 53974478283943814 249603469927820071 53559953883468494) (.seq (.w4 415527814490293154 139966754533580675 12464066224266434 54255961844154874) (.w4 131812514183850790 90990460923225138 53562195748783618 257624334360719278)))))) (.seq (.seq (.seq (.seq (.w4 405962454439112582 178813140358176771 380072181151372246 57352895353266970) (.w4 257624334242221562 67063348155582562 54961045122516490 53974478283933206)) (.seq (.w4 120412618987874850 428057093151460658 405969141703185102 291547500967210262) (.w4 278730657998902042 169381241738309474 33006680073376466 426822883064480250))) (.seq (.seq (.w4 63549626817386053 98592046071744274 54117238680262086 99151521269220862) (.w4 53834844567963146 428057419609867766 406110411767485134 169385184601347527)) (.seq (.w4 415527977713213946 139975121035396586 142922387979441450 11760086857885014) (.seq (.w4 33005803797679734 94367512133700866 122513639373868170 382746343798681518) (.w4 388648238443989642 383308499189303746 53974478283935070 257624321179200034))))) (.seq (.seq (.seq (.w4 306038837820460706 258751574105041703 388650415994898590 87898423548250822) (.w4 54255961828296838 379500284520499738 306038837820460706 257667546001509682)) (.seq (.w4 280701829070528749 24843703894084934 67769372320269034 426797186009471150) (.w4 84094315161650330 383301901866175234 54679411537946390 52155095815620110))) (.seq (.seq (.w4 120401928545174010 54255961853726106 290697630961445410 257624338668662306) (.w4 405966624725086086 322219761910589339 347134746771266910 72271356786841158)) (.seq (.w4 324048425962508170 54397382224318070 54818928992388614 120412618745522722) (.seq (.w4 52155095803563682 33006516819529698 142931600715743738 169386907040688026) (.w4 426190506029690130 241300060990801738 243834860760148530 218598066))))))))
def a2 : List (Nat × Nat) := [(3051,9261940813),(694,2596457948432341335263805918412829),(2126,508960089374580753),(2428,4722875431961890103313),(2643,9371518008726045433903),(1341,13577375657530480779281),(2760,900815592247369758),(1885,4612194978516762583057),(3032,563012080995901457),(1830,1148527865403908126),(2534,7379319194957042139153),(513,7379400266897160388625),(1667,1000552218960457256688280831906453248219994745303713607946094786907751751262519324)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72272297368689165 93805884975419358 415531009960124486 99151903500994042) (.w4 53974478283934330 54679411537946390 388509463827514894 200485721440325602)) (.seq (.w4 104229216333929626 383310130965579274 417473461614489478 71285728280918) (.w4 415529025678942414 56648903167221967 121527820049911414 57354892389058042))) (.seq (.seq (.w4 125895698565892254 76784156265752474 122519845737664162 54255961862909870) (.w4 428056745534237218 417545332696355534 203578269454369449 26248982749585066)) (.seq (.w4 75086827165429282 54255961869457466 53692994716637786 427361548015349010) (.w4 384155122905186802 200062018539817698 118718945655988714 212589368846128342)))) (.seq (.seq (.seq (.w4 130261464297702078 67063348187694750 53974478283933382 52144903786400394) (.w4 139965801230831586 138700147352610594 142498796823054774 125895698488962650)) (.seq (.w4 200482895177525146 104229216333929626 383310130965579274 428057093431430494) (.w4 352524612948926970 118723378239971105 41448631305310010 316174037058006978))) (.seq (.seq (.w4 138707551815009866 142498796823054774 197107123811069530 356703006138239134) (.w4 257624338455397834 169381589834337586 76784980900651514 379500293110696850)) (.seq (.w4 383310230099266970 406110411594608518 119557168814132115 119840576496275258) (.seq (.w4 125893658378838678 3871198193851218 322641214175248386 169382749239714710) (.w4 90285334595441366 94929074475830270 383308498878268946 339249362850875930)))))) (.seq (.seq (.seq (.seq (.w4 119706165617689318 120412601851520490 54255961824898950 405960465694140962) (.w4 330390344487700515 10920188543051954 383310229984317046 118019622083824990)) (.seq (.w4 341500312368385434 415530615192366982 363854625990839602 70598534700986) (.w4 3880715811754814 309834588182489210 169803355564081470 339257055244784334))) (.seq (.seq (.w4 428063492595197278 225401525748477474 41456598469651342 11339721229936106) (.w4 182018166045617698 75512923224610650 90284754540496674 56650436148135418)) (.seq (.w4 21893244899405074 383021260117191710 317013295250742294 142920184579821522) (.w4 325459283742235242 26115735542640490 118018806040038730 383309293700058002)))) (.seq (.seq (.seq (.w4 306038837533944446 63415302034099542 90284990763566602 90988424801881086) (.w4 54679411231753730 405970391607084558 121527201675520639 43568056022541770)) (.seq (.w4 17814972757245954 15387269406994350 322090216857862526 423269313033732498) (.w4 122515743895793378 340092142798700654 121112895869354438 321237043213051726))) (.seq (.seq (.w4 17804299555902166 320951896268418990 13480796744525258 136026946802487081) (.w4 306044098767693950 54537445731151394 340383410660256290 13452127639513726)) (.seq (.w4 402723928949433395 306034078901669478 382745402958884742 415540540478393602) (.seq (.w4 96900772882131598 288591666766090010 99162623974375758 182899947547592202) (.w4 9218423928591442 33006516896333826 1771899895349754 169811460181271458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 361066021866023566 52146419980373638 306043617835426830 54537445731151394) (.w4 383310230099274274 131247537317389363 306038850610335326 70650068152198)) (.seq (.w4 17806868193682882 198907206170652590 134899990300920174 11762715298696998) (.w4 53845152550822394 321237056293504502 117175639549087090 406110703940207098))) (.seq (.seq (.w4 87329631551204626 129411302129993474 424829146083823242 341784948404719218) (.w4 321237043117629946 17814972770225522 324059764668575662 54396815327439422)) (.seq (.w4 326031455271585286 136456013826270259 54689577654095642 380530664657716750) (.w4 118149480404684409 324753346019664478 428062410542747062 340092142761748302)))) (.seq (.seq (.seq (.w4 429460989060386050 340383410261929506 326065273648786046 288590240883737805) (.w4 306038846022690942 320961645570887066 43558534124479946 33014621499621378)) (.seq (.w4 364769066735829498 429464206353444605 354028848076361102 118159177460722302) (.w4 127300560787672706 361064107379199626 423271988775815842 364725150416702146))) (.seq (.seq (.w4 54537445731148282 379500293110696706 30058257924559950 17814972757245954) (.w4 118864506646507438 212871319476216882 25270357066587918 171488889414689322)) (.seq (.w4 122517152646763706 46092882536104198 1765448495076646 169526591863595514) (.seq (.w4 364867116443438478 169103692533271922 17804299457731934 70487242780590) (.w4 382745987259639234 407931901901509338 84103712720359430 354036733387671050)))))) (.seq (.seq (.seq (.seq (.w4 68191252840819326 134338234262165686 54397086199915002 320951896234853894) (.w4 264519680787293642 415540540478391210 96908139521179758 382746403929527482)) (.seq (.w4 68194432135502007 222588786996219590 428062410412985026 54255961858181462) (.w4 70487185500706 1772324727891394 169811460181271458 84944966813198990))) (.seq (.seq (.w4 132373514346236578 70586643023859358 119991716202228478 169099826977779574) (.w4 11762715226737918 76785363325883094 70862981147461974 182477735083050522)) (.seq (.w4 3881085032795534 17804299763515394 118864506646507438 382745403148797966) (.seq (.w4 127273009999849598 29347371958479642 119839236242609414 83390954143557346) (.w4 87058585819875642 130114765371803394 364732335896071802 428056736872338726))))) (.seq (.seq (.seq (.w4 54255961828297046 379500310291089606 40322207719034266 33013319807861974) (.w4 383311230826643962 382745403148797966 96900772918177042 428062410571583498)) (.seq (.w4 379500293110696706 382746403743011918 132507298308328183 121249007769685670) (.w4 288589819823729538 306038837432746686 54255962164497750 1066335323236898))) (.seq (.seq (.w4 30047735088611438 33006516896333826 340383410261918202 326030089276697214) (.w4 415538564825419190 361066022037729198 428062410360557190 382747181012420114)) (.seq (.w4 186729160249744295 215969417649003225 76779092478855318 379500293110696706) (.seq (.w4 117026848997057450 429460989060390238 340092142761750050 403537637329676926) (.w4 131663959896558414 11760387281984862 123498758840589222 9950669121662))))))))
def a3 : List (Nat × Nat) := [(2099,4685981954811600789533),(1550,958242970994518191202949988476),(2312,62127574605841),(2190,563012082338471967),(1690,958242062492147356833754071185),(2719,13422903373),(2723,75872812507153),(95,52593365031130189883990033),(740,8397548993341984968942638366572574),(2703,52593365022122442148651054),(3007,41712663706179864751357969),(1769,47153198833856610862473244),(1326,554650033196318366660557226014),(2316,14081254485702620568788255496486617737773682523052339582364819648111951889)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 428065752008696881 58198041742215302 106891778166426762 429472027146651162) (.w4 405968982860833706 927895592018995 426937000339246106 306043506177937414)) (.seq (.w4 3881085219188614 33006516896333826 340383410261929902 326030089276697214) (.w4 427219665040486247 426938864096579250 54537445731148282 354028848177162786))) (.seq (.seq (.w4 426972304946702974 415540463201616253 415672464001183662 428760364108293066) (.w4 426939482847519326 99152127187952122 122523565043156490 3881085032801194)) (.seq (.w4 33006516896333826 1771899895349754 169811460181271458 259005193106565774) (.w4 259879436751536774 429330473683460882 101826508536744322 306038837722025990)))) (.seq (.seq (.seq (.w4 54398434819640662 175010805892318726 30058258053272434 17814972757245954) (.w4 326030089505550254 405970314054938366 77337386664240075 284929541435493702)) (.seq (.w4 352761884087618974 109007930057100478 383160739190868814 190494420733207498) (.w4 111266047972938446 53834286222214666 175012661318190582 43558671575880562))) (.seq (.seq (.w4 31465207435953438 354028848030089222 169668845588910802 1771899895349754) (.w4 169811460181271458 405970314054935602 132366290337693747 52848518368669594)) (.seq (.w4 428065752008691126 379500293110697050 382746403871731630 405970314247875214) (.seq (.w4 235108758329403299 428062410351258250 379500293110696278 405968965654225834) (.w4 218495352494927615 86627559895007798 84802095670037842 423272014472882150)))))) (.seq (.seq (.seq (.seq (.w4 356986452453168702 326031420669102094 415532603378838158 54255961844166534) (.w4 71698436532770 340382955250722242 212066176795002 169529108827020838)) (.seq (.w4 169670722675084686 122382276687146258 292946402775336634 97327160944038666) (.w4 130959838551156166 290834812484000174 123923316410745318 408081178822905438))) (.seq (.seq (.w4 169521979181695906 59615389848510970 54255961871025746 53692994690287282) (.w4 379500310291090398 321237043455135130 340383410589994354 340092142798705370)) (.seq (.w4 361459438638148222 321798275078098326 235528118914195590 118149471615781582) (.w4 405395127656452106 136032624435986918 169381241738301050 428065751835550202)))) (.seq (.seq (.seq (.w4 54398486013609630 53833981285172742 54818928998680054 30057841542244898) (.w4 37788503418929154 121112895869355430 321237043213051726 340233284131433086)) (.seq (.w4 8381888568656711 11470163289506834 25973520750150478 320955508106789350) (.w4 9218449526826442 340092142803682134 41450950576908926 244297776326848430))) (.seq (.seq (.w4 233559507766415137 136585790437394330 422290287846690262 306037428711129794) (.w4 54398065452461602 182901472563889670 122100149936788562 320962646297355178)) (.seq (.w4 13304874884081098 24249663479817670 267056584703935786 25973125612248618) (.seq (.w4 306038837437738242 340383410660257314 50877755498238682 354028848030089222) (.w4 382745402958877394 214244701818262230 231305865432598426 306034568314559426))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54255961858191238 13311373142862370 131245162022470471 428062410555982662) (.w4 267049407813821895 25973267291898550 17955641441328682 340234512636511690)) (.seq (.w4 340383410660257314 211593970389722 169529108827020838 169670722675084686) (.w4 21190615101777351 201047456027446894 403854952475197938 235524987884078986))) (.seq (.seq (.w4 123929312136990346 120404630383824478 59615389848507086 54255961818859654) (.w4 38774095417387554 275926224709158102 31455453882163706 354028848030089222)) (.seq (.w4 13304870346363602 321243700322045234 144441471750711934 169381241880519734) (.w4 76774119215145466 382747181012157962 126840210440391986 109144604644153146)))) (.seq (.seq (.seq (.w4 127156378717588354 17950276885482946 123216935946104546 59615389848510970) (.w4 379500293110697098 122100149936795566 320962646297355178 405962467395446218)) (.seq (.w4 134065383492202211 240739164090729050 26254729316075402 322500502197569118) (.w4 306038837533937274 59615389848505686 54255961818859654 71286119672354))) (.seq (.seq (.w4 382745402912744898 248194431771454738 324333319445480170 361065632064149498) (.w4 127022122351397538 233560109045845442 428065752008699618 99151379515770386)) (.seq (.w4 354036733387671050 382745978370851670 117317041747242258 259317362844962078) (.seq (.w4 121114412106318866 340092142766729038 6979186587533366 320964905622376030) (.w4 279896862201161162 307867256848584345 8944177286810950 71999906296566482)))))) (.seq (.seq (.seq (.seq (.w4 429472027145602554 71285728280710 1900362082756034 320964905622376030) (.w4 332110470380987850 177682606023445301 332073709577375098 361065352951169770)) (.seq (.w4 279860535106144930 131945344578552006 428065752017350370 101263648726910482) (.w4 320963423624168970 340382955250717402 121112895869355430 169662768254363470))) (.seq (.seq (.w4 321243700322042234 215936115835218558 204705634016103074 59615389746528766) (.w4 379500293110696706 422330407371876174 131945435086130869 53552227127996130)) (.seq (.w4 306044051805769142 54537445731151394 13311373213116962 214420132791756231) (.seq (.w4 12318629886365270 403989930366535310 56648902810730898 127019747436729742) (.w4 59615389848510970 379500293110695794 340383410430612570 340092142798705370))))) (.seq (.seq (.seq (.w4 169526591863587270 408072056202924758 121114412106330030 382745982999013198) (.w4 12318306914381074 109004988324457690 428065752008694998 379500293110695714)) (.seq (.w4 340092142798710218 122102877620997502 382746403685344170 290844938747751698) (.w4 306038841897586470 13303431817276962 122102877621003718 382746403685344170))) (.seq (.seq (.w4 403990566158247867 357829069556747718 428065752008691070 54255961820038814) (.w4 182893960712628770 43568056022541770 13311373129875458 24844570443230482)) (.seq (.w4 322500747229599154 169381241937006362 64259726689116666 354036733387671050) (.seq (.w4 340092142786117990 317014789567883902 415537817852520378 244957383485402386) (.w4 315366866561477242 0 0 0))))))))
def a4 : List (Nat × Nat) := [(3007,52896371379896480273375290),(94,75871469944849),(127,554650033971144684645091221520),(2417,702637413339979806),(1379,626450254018327411922003664912),(2542,6420088487730982903838),(480,52594139839418931226304542),(2240,36541979061993151274912322378316886499968877314064)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58196770752242433 382747181012157962 144300734262346106 67634205374749910) (.w4 120411841536010890 64259726862258894 429472027146126858 340233284329875278)) (.seq (.w4 312516089745354002 315885668701638066 85651859495521726 127018690739112986) (.w4 428056736872339122 379500293110695582 340378960837152154 13310071438115918))) (.seq (.seq (.w4 53554323356722630 122102877621005858 382746403685344170 255090736076664082) (.w4 306046121775926726 54255961836171142 321237043455142434 13311373142855026)) (.seq (.w4 96241646829381062 120412614526837709 54396858566644430 405968965677942278) (.w4 131947341830860711 340243798142955430 54396858566648314 13311373166577158)))) (.seq (.seq (.seq (.w4 17111060903603474 428062410366193286 429472899360949746 354028848076361102) (.w4 63130282598312574 130960203693237294 306038841987640942 54255961844166534)) (.seq (.w4 354028847891294754 415540540511693438 119991753983241490 63123355831175490) (.w4 134903408972604462 428062410509979238 379500293110696278 340243256887542862))) (.seq (.seq (.w4 32734146983431550 121108335013866830 321244121510906906 131213981796346494) (.w4 53562071264996974 429473509246312954 375464115053202802 87337131556147205)) (.seq (.w4 266918591721443338 136029957369310466 306038837533937274 54397605890960930) (.seq (.w4 340386722033501702 278178024522843502 271552990271439922 122094944766070130) (.w4 340238056038540202 282503470358538670 330251303347752310 130115804515345454)))))) (.seq (.seq (.seq (.seq (.w4 306041882790268354 71861643980322 354028848036259266 13311373112315278) (.w4 429461710698915270 82832938220498194 4574503213797054 61996704197979046)) (.seq (.w4 320963423623644666 9218449526826442 122942354479842134 122657894547784942) (.w4 429461710618297694 306037626264817070 71861632315270 83082301923075522))) (.seq (.seq (.w4 307161417380210402 119287019382967850 122656258121735598 63122239020931622) (.w4 25545943941587978 129693398838608914 41457268576300290 306038837533937070)) (.seq (.w4 59615389848505686 116463297471514966 61996704064538122 54960400876897786) (.w4 429464184838751766 44413065124975694 37798394411943278 121112895869355430)))) (.seq (.seq (.seq (.w4 321237043213051726 340233284131433086 267378432584788398 134336395873687257) (.w4 83107512216266466 114070399474281698 63126409439288026 17111976791974922)) (.seq (.w4 127019747342747546 428065752008692430 54397085893593430 53692994699593222) (.w4 379500310291089606 183034685086838702 43558671722288214 31465207435953438))) (.seq (.seq (.w4 271552990271439922 321237043213045106 96908143828472534 284970618737076046) (.w4 68472591655964189 267339554628507594 306038837670382274 54537445731151394)) (.seq (.w4 379500293110696706 50877755556179886 354028848030089222 382745402958877394) (.seq (.w4 266955287875621590 325879580660933281 306037961382891530 54255961844166534) (.w4 405968965654227490 95773950445657519 267333816417067990 266912415802131914))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99162624076358138 429472027146126858 340233284329875278 254105573660928430) (.w4 405402549455890454 54537445719478990 48916664981858850 37796504943001602)) (.seq (.w4 121112895869355430 321237043213051726 131951778574576254 132477376511812090) (.w4 324753345788586006 131945344677780962 415536774125128450 379500301700902790))) (.seq (.seq (.w4 241833647622008750 194159646776438310 84103712822338042 340385197017204234) (.w4 408079804628402554 121114412106330030 224658142124779342 382598648483876126)) (.seq (.w4 306037377313738386 58196770752245282 429472027146126858 122100158696985690) (.w4 340092142798709674 194194938403826302 415681256523902209 315334654540713886)))) (.seq (.seq (.seq (.w4 306038837771441550 54397605890960930 429464184838751750 212658898413002) (.w4 169529108827020838 169670722675084686 326166509440705990 59615389746531866)) (.seq (.w4 379500293110696070 375420877300116094 326162957333933330 306039593715961770) (.w4 84092992252489606 354036733387671050 118863192011909758 223250767262853550))) (.seq (.seq (.w4 194571504127643002 127019575544060446 76785363325881694 54255961855822494) (.w4 71552170666530 118863192011908546 415529068717353390 122102877620994978)) (.seq (.w4 382746403685344170 17525877301685522 12034805650107606 407931580812037978) (.seq (.w4 427493782363772386 76785363325883790 379500293110696278 340092142798710218) (.w4 375419464560345466 408081028427091326 121114412106330030 194194938747889486)))))) (.seq (.seq (.seq (.seq (.w4 1199930220284225 14712279874083962 504978923388970 36386578834458990) (.w4 132372109687723966 428058995860639390 379500293110696278 71552165815202)) (.seq (.w4 196260641884022210 306044056156704050 169526591863586898 53554323035853526) (.w4 429472899004444194 354028848076361102 2932692094757502 204425078424014317))) (.seq (.seq (.w4 84092468609622522 13311274079421962 429472899323602374 354028848076361102) (.w4 204468775044065918 131672206326828725 53563067579569842 84103712822338042)) (.seq (.w4 429472027146126858 354028848076361102 405968742303083134 13309770807029071) (.seq (.w4 408079804628414206 330288807277561310 137722453567016961 87047612245544350) (.w4 115616965546673922 120404900794142622 84103712547217914 108017678073269486))))) (.seq (.seq (.seq (.w4 54961251280422394 182329155286795798 354030742028227650 72560554035709294) (.w4 340245795569607594 41450950944565678 123369515023140318 123753516229010602)) (.seq (.w4 118151202569912450 9223487682323362 123931038977163266 107565801577197446) (.w4 235103999449958634 124915208982695446 48355664621014430 25553760537348522))) (.seq (.seq (.w4 96901542568199186 41448803388430010 428065752008691118 54397085879568030) (.w4 53692994733147654 379500310291089606 354030742028234670 13310071438116206)) (.seq (.w4 423279676691384334 405969738768262598 127028032320220927 306046585716676282) (.seq (.w4 54397605547814790 382746403925984774 408079804628402554 4577856784936210) (.w4 320955447883666926 186723744153937354 0 0))))))))
def a5 : List (Nat × Nat) := [(2417,75871470182430),(2667,95666773270558),(2899,75872812507166),(3007,87420436062238),(1326,25913255363828860095395696168511067611080783285320452260741149)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 36672494505104569 194855002237371094 59614006494432710 131952976762963466) (.w4 306046585892449614 197495579260563334 186700624197517442 53833929811763338)) (.seq (.w4 340383410423268854 340092142766723802 129420801457456146 382736005572269474) (.w4 379500293110695582 423279453433958054 186735851907260922 115906618432491045))) (.seq (.seq (.w4 271979210008101622 123362105928653998 36662895298158430 169522065006462430) (.w4 84103330295124694 122102877355052270 44403594881338738 72560554035709294)) (.seq (.w4 340236896343237546 13303478844722782 54255961821358718 375429703568402978) (.w4 405970348589002494 427493782416692643 132515110737086674 84941235455989290)))) (.seq (.seq (.seq (.w4 132366715296229398 124070002399581602 408081264723299998 13310076082653198) (.w4 54537445731148282 54398434499299426 175153145403475462 354028848076361102)) (.seq (.w4 124588268892793470 306038837537219762 382746403685346850 13309625160115690) (.w4 282393727431454638 330528848427821498 183312397888463354 320961645570888782))) (.seq (.seq (.w4 71285877843402 339258137775121858 58208014687873658 41458771750487562) (.w4 405970391266042426 118155978765149363 308295555268286302 183314317407355586)) (.seq (.w4 340092142786122830 26116736517745278 382607543384876522 58208014590348570) (.seq (.w4 405968866590787082 129691324625365627 306042767592197590 340092142798700806) (.w4 341500312513751678 415527840643493766 299149232445566226 169387413464088978)))))) (.seq (.seq (.seq (.seq (.w4 169810167378027002 354028848030089222 382745402958877394 341500312526590678) (.w4 415527840643493766 382607367245571027 322653798159689054 159812277930863227)) (.seq (.w4 160797393106178450 161923967323804022 162767674995315050 163752815939883342) (.w4 164597215100997946 165723097828888870 166426768091713814 167411909036019974))) (.seq (.seq (.w4 347978080826757358 167839228217987286 150664607479828682 167130352471708590) (.w4 103657728027990106 130819492032351258 101265495783706786 379500293110695690)) (.seq (.w4 165019878547722726 320952067790017394 169668888669654346 9219102479035002) (.w4 32726356261545450 336583111780668494 171499433663995618 38781907713598898)))) (.seq (.seq (.seq (.w4 339394000273740862 148271477459063894 147145547486535782 211744003100446798) (.w4 321237043326288370 11338707534939350 340092142759128610 169390673340736546)) (.seq (.w4 340385218577241178 169805262361930366 70019186807254290 221030839048545942) (.w4 402161249299148070 54398434491314054 53692994731574790 175153145164147234))) (.seq (.seq (.w4 72560107468957518 339532921123449466 122098655304420662 340092142798709674) (.w4 11338707534948990 380215006082826618 240708701219663122 129130856893055598)) (.seq (.w4 56653082092050966 119005149637319762 308295830122073490 75509328542236994) (.seq (.w4 54255961820038814 30057257140431394 382745978370852054 341500312513750442) (.w4 415527840643493766 296007899804150394 321237043442155574 340383410589994354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 296076897160079998 246505316773727853 169387658370287238 54255961837340318) (.w4 275921427401353762 31455453575053462 169662768349380614 340383410267170218)) (.seq (.w4 415537856131568346 278036711576380370 354028847935063670 77626996364225150) (.w4 13309625160109506 405968961314566062 129550994844066771 120126793087520070))) (.seq (.seq (.w4 379500275930302462 71285890290778 26117157465040322 123921727558329834) (.w4 382607968199058466 306046731872177770 117451289447214354 235528071669555738)) (.seq (.w4 130403129283772730 59606000938716610 60307669520811602 379500275930302178) (.w4 122098058287841582 7398650408543146 26111986284962722 121109782072073950)))) (.seq (.seq (.seq (.w4 336583043164612430 428053477025186498 403257124434554798 317017615754009574) (.w4 54396858191126750 30051192886330886 339259396160815106 428063492595196962)) (.seq (.w4 382607542997299118 248023674769704566 375285229343935750 249035318506488510) (.w4 71285728280710 211430507488706 169668845588913702 340383410267163930))) (.seq (.seq (.w4 428063492595192538 169520080951914018 306045348921937266 296054412860532062) (.w4 118156790513967327 296050981346680918 7389515211409014 13310114703680546)) (.seq (.w4 74094927217878 382745978669966794 54396858567953818 306038850660140550) (.seq (.w4 429508019320204834 306042192095415909 382783890445774370 382739381691944405) (.w4 267625397535715218 415529051539047106 169523487002005538 316592370987346559)))))) (.seq (.seq (.seq (.seq (.w4 131241837629222414 429473509144335054 414825398397608875 130256529175552806) (.w4 306038837720985242 340067345090686854 417642626351039906 169389247716205154)) (.seq (.w4 429464880668680698 415529051539051226 145324253972310655 209887577596833710) (.w4 48919074426782870 221485035880450 279301648214199766 428062410396861142))) (.seq (.seq (.w4 429464880438252550 415529051539051226 326581343879594363 130256503400637890) (.w4 428065752008692430 43711833167212434 212177863115902 428194214442765782)) (.seq (.w4 306033893938241282 429464880438652806 13347557961962202 343896126588126017) (.seq (.w4 380073147380081826 90998002839785434 54115615194941082 387532754043733522) (.w4 57071269937220018 139967798116419770 295345773441912482 48906279382492610))))) (.seq (.seq (.seq (.w4 6263306078852942 265504997704925190 12033835189743246 306038841874517342) (.w4 180502767734033750 145316978075571206 52991373184799450 321246423316246050)) (.seq (.w4 419374920116404602 316601639521814169 419331321668505182 429473509144335054) (.w4 220302151933428090 315042343210386698 2182425399993078 420879588854398978))) (.seq (.seq (.w4 40463361525351490 265501278257480786 120401288531488650 116754810018796238) (.w4 169812885928743962 415529051537477038 32722731024581638 123367761614581014)) (.seq (.w4 428197766525333174 13303268600384922 429473509144341118 382783464894696878) (.seq (.w4 414403907515656901 125893469561497558 428062410396863838 382737809453682094) (.w4 353298928126996398 12798175677838 0 0))))))))
def a6 : List (Nat × Nat) := [(3051,1130573),(2282,6420120021174711599134),(2418,3529525552155931524382257226145822),(52,6420169578364141150236),(94,52594029185974438808100922),(2989,2810220589185035501469771602259082326690725904),(2719,6420169567918780686366),(2944,3164412462684039146176113809801232),(2979,36225539966419724496237874746376019975)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 193306915361074829 306038837681925718 267617838320004998 415529051539047106) (.w4 169523487002005538 71860560310162 125902330181791326 428062410396872278)) (.seq (.w4 417404887030107566 109989802779285697 131805024037833218 122100554024554454) (.w4 171771279458110842 121104830176367366 419897548908334418 428062410396860758))) (.seq (.seq (.w4 36243612070513910 18229157679140146 265501278261019482 169812885928739522) (.w4 405969678676067810 242140500185612807 242186422320571174 211039598461652689)) (.seq (.w4 87892204374139562 122094137111686834 32734181568491198 130253101785220250) (.w4 56367110216027810 43711726968965278 119697992155201542 145324520154927822)))) (.seq (.seq (.seq (.w4 415529051539051226 405970391610099722 324340002630839895 48909492345313366) (.w4 77757464514202114 182476532736010198 125893469561492338 169664211317628674)) (.seq (.w4 181064300348252666 415529051582435362 405970391321087282 419049576183005703) (.w4 87046138745652302 340101802193258234 130256494810697330 415531100408713934))) (.seq (.seq (.w4 421055089891291014 54114739059240581 57633919265473618 125468469448876838) (.w4 18233607315066310 428488131716259586 428056736872338126 121532003472838690)) (.seq (.w4 382736705923384802 90154096615075414 281134753384305634 62841945349228034) (.seq (.w4 242142871082574658 428477652024755802 382739226749644374 428062410396863838) (.w4 382783173187538166 114353102740067465 7252148920329574 8241056939708142)))))) (.seq (.seq (.seq (.seq (.w4 70722789161511666 72020282769670 340101802250404334 171212748949623894) (.w4 136026938167594338 426505317212819206 306038837815345210 169812885928750982)) (.seq (.w4 415528192787287470 346965831345308690 122374383612658070 127156808314328418) (.w4 169667144987770886 145316982370538502 229754707916559066 182471499139452254))) (.seq (.seq (.w4 105354691040969442 169381409378731522 428522856901714426 366698902516335045) (.w4 122374383921725846 123498720316689950 25967718114602898 229759294996816678)) (.seq (.w4 417360863682039310 169664215658204510 180642070703317498 429464880438645782) (.w4 415528192787288794 400472518897151250 353332603604110734 118152817297268786)))) (.seq (.seq (.seq (.w4 340101682277580802 129412078470499962 306038837533937270 429464880481775494) (.w4 415528192787288794 309705867730264115 415536774045576790 169812885928750982)) (.seq (.w4 169387121523204147 145324520256905722 145145090253074350 417405269517870942) (.w4 385278153713061457 118865872344122982 428522856903018506 338697841943711401))) (.seq (.seq (.w4 338828563463614038 28925296925288194 122093540031005482 273811189584174794) (.w4 259312415041596382 106752685993558250 9219798050737074 340101802139649538)) (.seq (.w4 182330984759891030 171210785979310786 426505317381907134 306038846169612346) (.seq (.w4 429464880438521734 24851846973035226 312836641109126690 324340131204769293) (.w4 48909492345313366 77757464514202114 182476532736010198 125893469561492338))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169664211317629626 180931104810803706 118857990929454106 405970391523723274) (.w4 276338172377735867 47219001722478750 3871773789720202 358812599531407874)) (.seq (.w4 130537969787413954 169381241871470198 169804214653100538 118865489830153646) (.w4 405970391523723274 48907825855897651 169390592002035194 52848192143958522))) (.seq (.seq (.w4 48915246460284450 123929737475457026 212551780339318 52856610128469654) (.w4 169378325567440026 180931104810803706 123220853333102626 68191227167222398)) (.seq (.w4 187262917290038822 35254936623455470 496938814474950 121108974879703062) (.w4 4433361994712534 290553367222226318 274516882906095786 415536773933367778)))) (.seq (.seq (.seq (.w4 181064300117563710 227928122793463842 428056745335009198 83389227543338651) (.w4 123359159798139846 40606500237814450 70813311245438 308012572508364662)) (.seq (.w4 404421230949502322 120409023999574022 116754810018796242 169804214423065622) (.w4 11751642578488750 170649429570825762 429462363486891866 109707434193389994))) (.seq (.seq (.w4 104467609831550226 143064014253665026 170647973512676822 387955125211178402) (.w4 135327665741957282 142639662857264794 169381241702911882 169804214653100538)) (.seq (.w4 415527793000776406 405970391650864482 97041661658832539 140812253079873526) (.seq (.w4 417361434919636766 123498750316320974 308010403549488954 16971209303330162) (.w4 108160202458860854 48912356827794394 316588982253191430 182471739428251074)))))) (.seq (.seq (.seq (.seq (.w4 11756805362095166 306038841718681434 145316978016071558 382739359984332718) (.w4 415528213939822642 41318519738380123 15977465340433414 429464880517283846)) (.seq (.w4 209957829168796378 101686466845543329 299570333385693910 211593906826890) (.w4 180642070462668154 169812885928743962 406110411869455062 90144777536839323))) (.seq (.seq (.w4 289851917808503098 360079529319533254 52571329681886742 229766630746031546) (.w4 325888071893060958 105355116243519226 125899344913173638 405970348588995278)) (.seq (.w4 229762361549556027 175153385968176478 71861415908418 316590631568352706) (.seq (.w4 428062410396863994 346998738234938911 199216287940552842 54115056871868730) (.w4 182476532736000002 124063959522284402 169381241977376250 428065752008692438))))) (.seq (.seq (.seq (.w4 429464880438645782 405966135297512154 114354855352250203 145324249408933262) (.w4 130397266701529006 54116585952580686 129694764633891622 353288817794556410)) (.seq (.w4 310400226666024334 193165808470142842 169663000040510702 70487195718662) (.w4 123924527611323842 169804214539464582 406110703940213054 188518396201047583))) (.seq (.seq (.w4 66228797393809158 87052826288392898 76634777378031206 54113682441045870) (.w4 316598925110607874 130397253828289986 130256529175547330 415536773933248346)) (.seq (.w4 145316960939224966 290001275077865390 114071605548526866 124908126581623534) (.seq (.w4 99021160747435358 97038642143757678 30188193450101170 341368723061149214) (.w4 182893952039461670 340099078 0 0))))))))
def a7 : List (Nat × Nat) := [(1720,110512663830605),(2991,29080026820258624899856826319832858652),(2719,702630267856723998),(2224,7379202074977243496465),(2965,5620471119562942477443136273407010345885565005),(2222,5313225310259565404189),(2060,5756032738068366057502),(1491,114852675792881423703466013),(1958,3040755524852938207292145752829983508572098857342247231517),(590,3529535459000718024387842055553052),(1415,430850287091444055371051122716),(3030,5756032738070715015198),(2594,290626294250619441509903518207983780757152505498792365751182798534610466309870538323992882588686181679120)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123083109404977289 125893469464366606 426795979249622458 169523473751278294) (.w4 145324520154927830 41456040215515866 429473461910177246 426834006999248418)) (.seq (.w4 359939088056526881 429462363541146034 54117006788331374 306038837543117606) (.w4 223854792049274758 188803298494712234 12177527335363258 76637315747876126))) (.seq (.seq (.w4 3871610284476378 325879571989726722 130117376726344486 130256494810697338) (.w4 290002610950057826 428065752008692430 429464880437991742 290037168317862618)) (.seq (.w4 352062775277588449 262275942685944114 96477899846781702 54679265236814466) (.w4 60026190249657850 59463416393959074 57071141102880394 227928384969445334)))) (.seq (.seq (.seq (.w4 428062410396863838 405970391306145026 250301638325996215 121106058287977206) (.w4 273813191028966510 265507677726252658 429464880438518266 415528214020428506)) (.seq (.w4 144046909042496247 428062410625451606 59467170310860718 272444982211839490) (.w4 5842051027508937 69042327393996326 321663211525442846 123498750376480438))) (.seq (.seq (.w4 169664215658205942 181064300117694782 429462166008827938 182471499126473430) (.w4 48907344508556374 54116779372380162 306045348715111206 405966135014272902)) (.seq (.w4 170786516544295671 242148652231888554 428065752008690358 290001275034480558) (.seq (.w4 387101212703754935 62841687580280458 142639534002866194 227928384969445258) (.w4 428062410396863838 405970391306145026 28922419569533599 127448578500922738)))))) (.seq (.seq (.seq (.seq (.w4 118151228363838666 275636159912805846 48908091925268666 132086159359017954) (.w4 272397410909627306 183180220177783522 183316160055940162 169523473806992030)) (.seq (.w4 180931104810803706 117175639377514530 405970391523722818 130260858502548151) (.w4 428062410396863158 250269384211769982 317721836002935530 33848446450474410))) (.seq (.seq (.w4 47367276650233858 169381241868590742 180931104708825810 41456040457211310) (.w4 25551956592493618 52852109155438626 314443888017345206 92256204852505170)) (.seq (.w4 54115232951372298 382033954460075898 120403586405566298 131802575615364342) (.w4 429469785280425862 54122142458817810 87057975697417026 405262211402108302)))) (.seq (.seq (.seq (.w4 72692830501146594 131804929253508694 169523473829271886 382748663010366166) (.w4 36663380854507074 25551956592492998 52852109155438626 405958438746655414)) (.seq (.w4 118997152425346099 56367105896552690 30193364789691410 415528214152937478) (.w4 183315760860827682 48907632270054478 54115379213041666 203268732565922598))) (.seq (.seq (.w4 273808389333133022 132504867320573746 395129112236723878 48909298949627326) (.w4 72020163495150 182335795247651554 267753078066578482 120402040150760826)) (.seq (.w4 428062410397127378 123220853333102626 52848192015379070 224655161448008374) (.seq (.w4 57071141080073882 130398877326451494 289992539077545566 428062410396871294) (.w4 137125179645570990 26389054437401842 16968834074090934 169804214422409938))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12456884832767406 428062410396863994 335590183886335522 120414027490461714) (.w4 87057974821498130 54122414178770734 313074814259112122 125902364336914786)) (.seq (.w4 62430139513639630 306288810265227182 138700529329965338 247075005426248454) (.w4 20626411041656206 493790280615166 16258085450612758 142781143331307986))) (.seq (.seq (.w4 52566338944704746 193163686793905594 70486901336198 269586354797479238) (.w4 169662716581064534 180642070472759614 429464880438645782 3730301617902298)) (.seq (.w4 415536988535197246 428058240110890490 90992513914536763 286192433547511954) (.w4 304209464985725570 326302076774058146 306038837533937414 405970391306284934)))) (.seq (.seq (.seq (.w4 114352171029793427 272586437063543218 20618920383680357 119135858043586978) (.w4 16257724750692366 299563470024419102 48917416381063798 35958430677925998)) (.seq (.w4 427641383210126706 109572452022033550 84804578133739854 16959754387916818) (.w4 289996550544362802 415532612110061526 180642070472759614 169804214423065622))) (.seq (.seq (.w4 169381409193659822 428056745519686138 405969678689044206 280845354174947379) (.w4 316317463134543494 265369405560524550 145316960839606362 17816398422282970)) (.seq (.w4 125901363620159538 415540497797157582 634368014789906 293933940295671210) (.seq (.w4 326301312183771590 309701250773618438 180923214681014978 123220853333102626) (.w4 17804299495998618 306038837539053618 267659907699912582 97045789264914229)))))) (.seq (.seq (.seq (.seq (.w4 425242017018218930 56511283588046466 428057093127743698 415527977967489742) (.w4 72701154135181674 366833914875415830 274837519331176366 135327665741966097)) (.seq (.w4 54116439840595586 267616605520341178 52847934318647630 62425925979800730) (.w4 169381241702911482 429473509246312954 250416027388160638 169662922991406390))) (.seq (.seq (.w4 124628227952022534 429464120274786390 306043330007993266 63796910943186822) (.w4 428338151550814586 64247456088927790 62423765547814358 358251062836136582)) (.seq (.w4 121115747742328642 273813191316930566 120401679740378490 227374475866084054) (.seq (.w4 123220853068469274 429472125932473622 48906395485016946 54116779372380162) (.w4 52991373340123942 250489933767323170 326629207003178049 325880319649188161))))) (.seq (.seq (.seq (.w4 386545395948825874 118149497613258174 171215510821735794 428062410352952470) (.w4 121532166681593414 84804282117850594 119006544427855122 115768599644800026)) (.seq (.w4 271985351811337702 48767023644478942 415959544825851170 229757779006916970) (.w4 169521979179213890 428056736872338134 169804214423065622 44402796005625262))) (.seq (.seq (.w4 105352388822500718 121536482774158570 62418182426658274 128963131170434990) (.w4 234822447183234942 271986532883171106 25403990724647270 48767766743944526)) (.seq (.w4 353332255955034274 169521979181306670 227374475866084054 123220853068469258) (.seq (.w4 6122224677489942 340092142803682542 36252584191790462 405960916955760366) (.w4 140817802414031663 317822306 0 0))))))))
def a8 : List (Nat × Nat) := [(1935,7416307269694101651533),(478,5172571582402045162899294892171294),(2719,85770296205342),(676,72846082567421924259504174),(2060,900799098700537886),(1779,43525941696601567424634910),(2320,1225032430126489617),(2955,1094416071165714492796907503674),(2888,33400078685979690199611567888247767087),(203,2241441338126324338397746233342712762666983437),(2424,27120120159608502736396879436855224534889065903504943598911546)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115758124032009697 271976839186154754 99573330048647966 360813805511230) (.w4 34132605704546050 273812937881750926 203859422372102958 32862583831342530)) (.seq (.w4 169664215612598406 227374475692941818 169804214423065622 429472125932473774) (.w4 48907632301768814 116322749225435138 121535671269787138 250443466869376482))) (.seq (.seq (.w4 177832740096421138 87052826166372566 125471274365814374 62429482482473346) (.w4 116754810018794846 175160910707361350 316590631568352742 406567808552869938)) (.seq (.w4 312511602484519485 131099283355673390 219199168625846074 131243929485641890) (.w4 325878657173231446 132086150878932894 52988770553113890 415536773933503186)))) (.seq (.seq (.seq (.w4 145316982370807686 382737324126442202 71552011284398 316590631568352706) (.w4 250489938406613042 51584015625166433 16962563346605882 306038846122438486)) (.seq (.w4 169812885928750626 340092142803684782 72411811087035683 144048970552117762) (.w4 306044391124306722 203905825487925126 405864120972553485 306037342900003774))) (.seq (.seq (.w4 316590631568355206 144610730929595183 103655842741424126 417366691890272342) (.w4 123498750247243166 273813191027262790 306039889802496026 182329176808173446)) (.seq (.w4 48911867273876546 76633720947277826 112804397698583474 415528192725681666) (.seq (.w4 3735291226598674 51589259795046062 365015082107733310 429464880481766750) (.w4 48906395429835482 415528192747569154 126881780093332771 223424557475113714)))))) (.seq (.seq (.seq (.seq (.w4 35964391947698646 124631401821963706 405823237197865986 406524098651432174) (.w4 428056736872336734 382739196732190638 30047838334030938 70730966687090030)) (.seq (.w4 316590631568345090 415528192664084530 3735291193175314 51589259795046062) (.w4 251578849800422722 131954484368185430 24840551217302982 415536773933501790))) (.seq (.seq (.w4 429464880438652806 182471498854240986 340092142803681390 289999256335485874) (.w4 415914848313482190 332637346682177898 428062410629516686 62427493686906914)) (.seq (.w4 276385631701643182 121113750681364281 193170636334244470 3881420085461474) (.w4 169804214571171842 406110703940213054 144051508869897903 54116779454308858)))) (.seq (.seq (.seq (.w4 136563599786713894 316918702832165678 57638691176255509 203871302203941678) (.w4 105344052689576442 429462350829127170 200906871879609618 306037785280062706)) (.seq (.w4 145316969716067874 332822081739100890 188662900592154797 54398391781234774) (.w4 18789083996429702 25403132009850962 67766318379109710 274235352292204210))) (.seq (.seq (.w4 306037394380763002 123220853068476294 54116779373564990 123369514694288166) (.w4 405969966241744314 56089315975403171 140668779669690542 351361290927279898)) (.seq (.w4 62425509443741498 341362341079884282 340092142761748614 429467384394092578) (.seq (.w4 127408834045619746 118151219675077006 64671803134255726 358816916057433914) (.w4 428899409249767058 169381598185066150 180502767734039034 56511283588043798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105352388822511534 358857800062010882 192749913839963597 362634841236470) (.w4 299563547194887538 219208536120958566 325880242118265674 229757779013214386)) (.seq (.w4 12606955416784398 306038846123875278 169804214653103650 175160910707361350) (.w4 105345031610632154 405966135235905026 299291107951881494 52850665761222574))) (.seq (.seq (.w4 17812038295989794 145316961114456418 353576503053463470 373309527250504330) (.w4 57634658125817790 175149528796301038 124071021686363202 125471274092531034)) (.seq (.w4 32734306114279118 120406103199788638 429464008790319610 341370458279185838) (.w4 48907271492010046 41456040417492994 406110703773484510 275495078985764187)))) (.seq (.seq (.seq (.w4 123228777534784194 144469619901901171 341371841433898910 12643578813023982) (.w4 127864228066564293 127908255970955178 12599907264563521 66931093556102894)) (.seq (.w4 127907581670917634 131663964126518285 28226836569067058 278310610274943726) (.w4 169664803950241414 123221196929180154 246652865955828594 373311940982539478))) (.seq (.seq (.w4 382739269927108702 145316960939212910 52847934205407150 48913920136392226) (.w4 405966135257792514 122099921405586710 306038846256513382 98456806003219759)) (.seq (.w4 295761491896633122 7812015171248714 122934207145118942 276480009313914226) (.seq (.w4 42018470408429158 62425097051905166 120124624052227422 123221196699012342) (.w4 183034684968733974 316590631578569470 193163532289772954 373311941081240334)))))) (.seq (.seq (.seq (.seq (.w4 382739269927108702 145316960939212910 52847934205407150 48913920136392226) (.w4 188808190725521410 42724218663185682 265510241821728190 127439631926624978)) (.seq (.w4 12179554789043434 246642549450018078 306038846169613226 181064282981478278) (.w4 123220853333102626 71861285879918 317012805550679490 415539114765913434))) (.seq (.seq (.w4 222300337126415203 415959544963730902 355672699242858 274235351956265718) (.w4 126595275903405454 41450860599905734 341358780198886350 415536774045574594)) (.seq (.w4 169812885928750982 290037168317861294 12326764752735805 56514457823677810) (.seq (.w4 57080731803789522 289993947778715298 169668089576361682 211593879290594) (.w4 429464880293158266 306046349368955610 296511092824412878 58906792984915073))))) (.seq (.seq (.seq (.w4 297589421387088834 169531105912489326 169804214422932726 117175639272000942) (.w4 25974916781639254 12362103814565410 50315157515082909 123356419505456202)) (.seq (.w4 39759467933537026 274235352166113514 169664215524639070 36243612124386326) (.w4 382739274049595602 306038837554645178 38914987394674566 24848269150717350))) (.seq (.seq (.w4 52992846643793954 380026780192943650 76634339303823878 317582721721370478) (.w4 56515905141409802 62418817806969042 142639843587329698 405970348588995278)) (.seq (.w4 367960914588114287 365571070166897554 55945962875333170 54115207159941658) (.seq (.w4 139965650861630786 57070956592955742 169381241702918354 117880752988955130) (.w4 12362103706430078 429473247254490753 79879216277196206 107913761526713294))))))))
def a9 : List (Nat × Nat) := [(2883,18300318671531778253001),(1963,33400078685979689719924153381370060817),(3038,71032656948989590088818734),(2251,581892573406598817101684252718),(2989,37783101264009319013539868),(2036,1225041227561934865),(2543,8965325233345331927151784217370670),(2060,79173226438686),(1883,60452083911454127322152990),(87,7379260641016403304478),(2961,940872212921259530094995955744),(766,735093659105882386360218666141866083909752)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 99575185413049337 353332187138692450 132508071505890470 169812885928750730) (.w4 183175426862551918 54116865053107686 131663955601204006 107922858428277242)) (.seq (.w4 273813083658069485 257210350953242186 127450159157283834 193026793296299934) (.w4 255512941009114490 38774533149623962 54123367541179362 340101802365091842))) (.seq (.seq (.w4 169519921812930910 428065752008692438 429464880438645782 382739196732183258) (.w4 405969678559153410 176419821456490847 58900471053617666 304909510204263014)) (.seq (.w4 120404943657703758 56519165002715854 58946212191088558 131943210030011805) (.w4 316597293014912682 428062410250585738 12362103706430078 265642024305235661)))) (.seq (.seq (.seq (.w4 116754492294235518 169812885928743958 117175639329148334 415529047167934514) (.w4 406098398489412614 77626416793562719 169381589602864902 405970391652311546)) (.seq (.w4 131239522752965719 399352284962686466 428062410628083382 290001275029499822) (.w4 317583425360855390 120405051202930846 429473509144335054 178394362824994066))) (.seq (.seq (.w4 212595575060368754 90988493557018442 54115207230850926 72702107880327034) (.w4 62427034255691658 131807613828269654 428062410396863838 56509698767917090)) (.seq (.w4 417648171378356142 405969966408335710 122093432867037659 295911553974995266) (.seq (.w4 169804214412447414 242142853864564198 183316159956982138 131662508302340962) (.w4 316590631525620830 406111086077357998 272827615412858130 346573540705119222)))))) (.seq (.seq (.seq (.seq (.w4 194719766287814286 59469386466135698 72020171883734 304918147605142242) (.w4 41448803469828914 382744449373900186 306038846169617102 180923545680031266)) (.seq (.w4 169812885928743962 319661702042422702 366835413807073410 135323366720216878) (.w4 279303254706294390 169381241697406934 145316961126130170 121530422683053998))) (.seq (.seq (.w4 405968965711495490 145324258248008575 11333128214622126 361461857048800802) (.w4 359939276947921002 130956763456146770 210201839243562610 428062410499233006)) (.seq (.w4 169804214422411582 415529051780743490 76632745676571654 316590631575292890) (.w4 419468489984904498 319695583587665262 124877861357694894 63265373305242858)))) (.seq (.seq (.seq (.w4 41307928482614438 219209622680963502 125471351629480662 120409444765997442) (.w4 123219234129125882 415529051780743490 54116779373560838 419468489984910118)) (.seq (.w4 319695583587665262 340761051006578606 342626242421794146 180927380845171410) (.w4 169812885928743962 419479764593606978 336760004050748782 254289846222658617))) (.seq (.seq (.w4 133070445665917033 140812162929856346 353322948541881402 188521591552279326) (.w4 428062410635421830 169804214422411582 341359884009278894 316590631541604462)) (.seq (.w4 340796637678734674 11339643534249238 340092142803693202 382748280873231230) (.seq (.w4 359943927229295890 127160123980974442 340796646269849070 419478359764700438) (.w4 340102558053893486 429473509144339326 405968965711495490 24849244385616767))))))) (.seq (.seq (.seq (.seq (.seq (.w4 169812885928739558 415529051780743490 298056572091827206 97886374442244289) (.w4 387532599234725394 317578508422679890 342766155082175914 280290731946607766)) (.seq (.w4 418632105426879190 120124619711516278 145316982370798838 118012144387960750) (.w4 52999344539897214 139967007763410466 169381920258203926 405967041577820666))) (.seq (.seq (.w4 55251525911293206 48910462694533874 25415183483086242 16540380804349954) (.w4 419196202152828926 118853627422255570 180362029955748562 169804214422934542)) (.seq (.w4 382735945440365998 78602993587520994 62702148395143126 366833914880264154) (.w4 139967106913873530 306042763179667334 340947102203096338 418627256181788422)))) (.seq (.seq (.seq (.w4 415536773933240202 382739201312370566 405966380051926398 419193015327436411) (.w4 169812885928739578 415529051780743490 336724197133852950 418634037901460846)) (.seq (.w4 414695346857739271 95496340934298962 69320392076627214 123219336921812582) (.w4 382735945440365850 175010642717115874 48907460499547622 359938254941782018))) (.seq (.seq (.w4 193030559998223406 59467492425405278 78609534549569454 96619204515270002) (.w4 251719720402355722 36244058945949482 319692594689024506 418633320692255666)) (.seq (.w4 340762760403561750 69316810286894418 134907867201873722 105343116114857770) (.seq (.w4 341366167810672130 319694299782259494 428065752008687938 319732778360844206) (.w4 10916842659585789 26111986367926306 49188487989014050 231161760743358766)))))) (.seq (.seq (.seq (.seq (.w4 169526274295791830 180923545449472506 118013566263955490 261186275262792422) (.w4 368662355626233553 273813264121011810 169804214641431254 93673904645672242)) (.seq (.w4 142641810388879270 405970348588995278 59886835788193379 133493242410634138) (.w4 297026956668109230 180644668940288006 118853567002119598 114352067662644802))) (.seq (.seq (.w4 41306888904314850 128290572313503138 317437380220879162 180367772514586106) (.w4 306045348750364706 429470201892247886 193772726325022046 211336035767685)) (.seq (.w4 306038837787828474 169812885928743962 14297536315458278 297590443508018083) (.seq (.w4 29211131469955078 128290572238269346 26110367008489786 318140934362694338) (.w4 169804214422416930 319698311104106454 382745287002361182 406111086077350606))))) (.seq (.seq (.seq (.w4 318701140056383075 429464880524897670 415539114556986074 415527776110550627) (.w4 195134132089684799 143059659174382770 10916598172425982 26111986103291222)) (.seq (.w4 227928715727798978 135322769695911854 382736490905280098 405970348588995278) (.w4 176140316778802454 59322502806839238 130254648048158362 125891403555481714))) (.seq (.seq (.w4 135321304886739774 120405274449616482 429473509144335054 273711619609930366) (.w4 405820153469937465 182892246863908018 54116779147859026 306046731689599782)) (.seq (.w4 145316961114465106 364345853301567406 410048398310188325 26111986367926306) (.seq (.w4 229728978113473150 319698268054300786 180367772514590306 382740781860327458) (.w4 277894543061919014 364304879266245538 118863020444028190 334642997775635158))))))))
def a10 : List (Nat × Nat) := [(2719,8389238814),(1806,1094414560672581309610285310010),(2271,68726993723469),(2255,346809610054918173),(207,7379202074977243488273),(1944,900788652467658811),(2377,544485186746460091323574684921990572507140)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 319690386988806061 273673707686266522 251572140176026902 11192493861309910) (.w4 428062410351256958 26111986367926306 316590631568354850 44265811170274578)) (.seq (.w4 404837031104941262 118149458958290370 195141489167640078 51590015810211342) (.w4 261142174580671806 180931104535683578 169812885928743962 26116560218033582))) (.seq (.seq (.w4 182901047031835262 340092142803686482 273673707686267646 337677479236543782) (.w4 129693201150716106 136165918904358254 334616437638374334 273673707686266522)) (.seq (.w4 306038841828901606 429464880668683810 405967041535611610 178669280491773539) (.w4 387387541286225402 306038837554783618 114351608115168834 428056745577227682)))) (.seq (.seq (.seq (.w4 31878030343384338 209916232656159742 133490523779433942 2182425385567598) (.w4 268889290161848790 180923549685060306 93664425730705426 142642948745006586)) (.seq (.w4 143063331555449166 122094940540051962 429464880529212566 26815669369639642) (.w4 405969678676077182 334894128846635071 53835265522338574 83116682018620930))) (.seq (.seq (.w4 338966307385835830 143068150317518222 273668317519614678 227927220717161778) (.w4 125892082185216894 145316961114465106 142649124769836974 405970348588995278)) (.seq (.w4 228775810668932374 248617130543486674 54124733390458062 133493483038902182) (.seq (.w4 16548747366564694 268889290200252418 227365078350503678 26814118800069642) (.w4 120407877074748994 180364800218171578 382740781860327458 123369471971496654)))))) (.seq (.seq (.seq (.seq (.w4 268926545095099834 205969316367506569 16547188539203758 54115379127848658) (.w4 11051867947608250 2183005425434934 125891403555473594 169662669337207634)) (.seq (.w4 169804214422416930 429467401548671614 428057342289847166 406107362310558414) (.w4 120552818177191186 366835474007526298 76633896774600186 227927852148529618))) (.seq (.seq (.w4 280850009707324286 142637511146145954 122100115963969854 306038837539057470) (.w4 428056745577228926 176424037900725522 92118413642115634 53834427990345270)) (.seq (.w4 366834177118635522 232573065710472822 125902669281166486 169804214363172386) (.w4 273668317519620734 77761137060814638 169381920187027206 232616273111097850)))) (.seq (.seq (.seq (.w4 105209276532853657 76493180760820226 120412846371179382 142640302821289902) (.w4 405970348588995278 401184303158569827 143072647155483798 77764560045550434)) (.seq (.w4 139963498867400494 169381241713006926 145324520256905722 319696885120839598) (.w4 10731301510913634 118150163013107722 121110254713118430 127160046719674170))) (.seq (.seq (.w4 180923549734219402 99014408833273114 26814118926419458 318144104246349326) (.w4 169804214422416930 185047719306530142 44265812108191581 124905296430435742)) (.seq (.w4 123922964132211954 51588138791675350 126600382482025906 306038846169615710) (.seq (.w4 123221196699021190 182333768025967898 183034672194327630 340092142803686486) (.w4 54116865054411698 26814118633612070 145316961114465106 185046293136879534))))))) (.seq (.seq (.seq (.seq (.seq (.w4 335173374412390705 121112762984104906 169531097397798714 180923545449472506) (.w4 118857991194087458 340773437701161722 78610299119668510 182471498909822894)) (.seq (.w4 340092142803686486 316590631568344730 51585935241710898 319693556365078154) (.w4 275681944536164990 26823597819895453 209957829193050750 134195031437152077))) (.seq (.seq (.w4 128989539545197214 404131303447663978 51588701371180502 26816137656602034) (.w4 429473509246312954 273673802481601818 30053039538639962 59471967618663790)) (.seq (.w4 316590631528105670 229861400536219710 132797406102619706 17387670489865170) (.w4 63264453898734902 114359992131327214 136595402683787818 120410746152488698)))) (.seq (.seq (.seq (.w4 227374475968061946 169812885928743942 70487026373722 72130121057248706) (.w4 316590631568345854 17385169748602130 139265497932437610 169381241880514570)) (.seq (.w4 227374475968061946 72414619772195846 145142247204663214 299990076453752014) (.w4 119275551836153574 251578158413059310 230883511131248746 351850173367546))) (.seq (.seq (.w4 53833130857139150 121107647667969758 169524994464622338 180502767734039034) (.w4 429464880438514694 175012631014740698 183175426869367666 71775383519342)) (.seq (.w4 106752599771915714 58063875525905410 2183327684559158 382739201210130018) (.seq (.w4 52573570677714194 119419965831712782 363326163483041838 299985549201181374) (.w4 17381339915036474 359938787314699574 144057805340868666 230886861312167958)))))) (.seq (.seq (.seq (.seq (.w4 36662895307196426 306037342882955574 180362030245686818 169812885928743958) (.w4 273673802481601818 9218423916794738 340092142801060986 2191092648840326)) (.seq (.w4 58026076920153830 415536773891555646 229720538225651590 120404647376269118) (.w4 105353690597502854 405957352027784706 289286223306600255 425530578670526174))) (.seq (.seq (.w4 306038841931794034 169812885928750626 2189782931155582 265791209133410022) (.w4 127585557620654210 69032856901066778 193025161219476766 353332053871760798)) (.seq (.w4 136595402908043450 242139864774938398 169381241795185922 415536773933503186) (.w4 180923549788090246 169812885928743962 175153385865947774 71388969505858)))) (.seq (.seq (.seq (.w4 54116779111032258 405959181391045414 335170033240414627 340799523981820222) (.w4 425664259734054714 230883614210983354 340092142803683046 169528060997075006)) (.seq (.w4 145316982370807330 406109702971010990 354734275019711359 354776413004836742) (.w4 234406411140663413 59463747122572338 137151287604348418 214977829984212230))) (.seq (.seq (.w4 11051808028953954 68900675199770410 72418008438350658 125893813066204738) (.w4 306038837533940046 325459180759354710 309693640010833698 41450950821088654)) (.seq (.w4 10638627590440062 52847685186420742 341504697772216354 319694613238460294) (.seq (.w4 253445421376023166 280706235723095565 317019488449922250 335737432700821662) (.w4 121105963837490842 353321466713935134 253408226867094910 395161370))))))))
def a11 : List (Nat × Nat) := [(1855,4077120895150595765653797784109087),(2978,497689981088543791738708680735),(412,33400382889931863307372359611475935263),(2271,8389525581),(3014,62284198394481765536978953686294623021391439379061400157225066597759506938161125913996403620721696187212887090217877791695831047)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 10626915214634777 275493640011711810 26107562440072570 325464850208722250) (.w4 41448803398919518 123227351516384666 120128785875669714 181064300348255778)) (.seq (.w4 406103204927311906 415527814765259391 329966456829551487 70306181839785786) (.w4 90142582552987306 122091998449311334 306038837533938634 429462187378028422))) (.seq (.seq (.w4 405969966074889226 281408231037896363 363850316973570 274235351956262258) (.w4 180642070691646814 428057432530161698 56370533435908602 393479221975789486)) (.seq (.w4 366698902516335045 266632530027282838 387383138880916886 142778463312749986) (.w4 419609575347912706 180360264727604890 429464880438514702 382739961216701146)))) (.seq (.seq (.seq (.w4 415528226903756082 142647200583583930 405970348588995278 97325606254708207) (.w4 212595630926801458 54115606614314118 85649982324414858 143063120854060662)) (.seq (.w4 382739961216699742 57073404550645314 131813764235202042 405966624725086086) (.w4 237214894278346223 66923370895846322 230045867980162554 340376229417387758))) (.seq (.seq (.w4 410040268016387098 78603628905434546 25975822737016386 415531100235828554) (.w4 382739961254457262 428057093182786866 53457450321121998 262275466082722537)) (.seq (.w4 55945924108421646 75788780354996738 78609053469444194 143068657134405186) (.seq (.w4 139965650599095794 415531108836378094 169812885928743942 142649124744792918) (.w4 405970348588995278 64112344986977775 117730111005459970 130261000229947778)))))) (.seq (.seq (.seq (.seq (.w4 102114086874721798 169523826172824858 318140934348670530 313637858739819526) (.w4 382744939121807318 279156534352614094 26815673545064770 120414027767678446)) (.seq (.w4 111505695429963654 285488308164037122 72693504849680914 78605351333465994) (.w4 313637334781331010 415531108763378514 169812885928743942 142649124744792918))) (.seq (.seq (.w4 405970348588995278 176982788448880111 62420016050150302 118153096519158146) (.w4 169804214546018026 429467401548663638 142920549652827486 428058240182329850)) (.seq (.w4 368529249215950098 369087024763702122 57080216359343726 125891403555473594) (.w4 429467401548663638 306038030255852894 405970348461730430 54961388999321759)))) (.seq (.seq (.seq (.w4 122091740622425130 96343952815752698 130262018075862338 118149480444007794) (.w4 26951231423185006 84947703707018826 16965934845855762 415532612292906242)) (.seq (.w4 169804214422411582 429467401548663638 142920549652827486 428058240182329850) (.w4 230007309165210902 68893614392413270 382739961409506134 53416832617612866))) (.seq (.seq (.w4 125892082185220014 142650125554753978 405970348588995278 111115461120732438) (.w4 338973406953932894 139967158121204078 130252878628462334 56368222460258894)) (.seq (.w4 131809928556645882 53416832818289078 429464880657010014 382739961216701146) (.seq (.w4 428062410396864470 338932687723769106 120413748289678470 169812885928750626) (.w4 382744939387359198 401079046346183374 125902497615646325 429464880378749822))))))) (.seq (.seq (.seq (.seq (.seq (.w4 131812896487314138 306038021427760902 130227118350479238 365850006816620878) (.w4 415531109011364174 131802287917707182 319729728735358854 123506580310003193)) (.seq (.w4 74669172645889602 75367684634126522 84937731021014530 143069413061756666) (.w4 169804214377196678 72421118055484246 77761137060814638 169381920234737414))) (.seq (.seq (.w4 406110411881128442 75368315989044359 103241292377697918 296186410191752822) (.w4 180358765983640634 428057432530161698 72414607108415994 415528231157968814)) (.seq (.w4 121397866265554194 340658241004182926 31878503682084710 6693455561163778) (.w4 279156783264508150 369087668901054378 418771352588716646 29206870734480194)))) (.seq (.seq (.seq (.w4 169804214641427174 280843868130185182 135321468135223214 306038837554644462) (.w4 405969523780169606 279164174905017151 121527167258797654 118013566263955490)) (.seq (.w4 428062410372350722 362022543584989902 54115207167809842 362094762097445806) (.w4 366273155294893873 338977289604369762 275775110693453934 145316630025150098))) (.seq (.seq (.w4 84937447286969050 227937043415630594 139974631618191954 120414027642245078) (.w4 53414006815392574 169389247684218846 314454973319032710 380063290502353814)) (.seq (.w4 55945962761295062 53834402207173146 62708792652137986 401035448113375418) (.seq (.w4 280844031009689482 142920549490952202 306038837533937622 382748705783754630) (.w4 121113672317381906 220050710561885494 306037544755071830 169812885928750982)))))) (.seq (.seq (.seq (.seq (.w4 316590631568353918 225113651172322578 123498741817093646 429473509246312954) (.w4 54116779111033470 70487159939878 257023469500835266 324470784383323454)) (.seq (.w4 360791334243601870 410040396832378226 169662918625263826 429464880668680698) (.w4 12882825627767514 326594022643666226 142647823236661358 132188578595286294))) (.seq (.seq (.w4 225113501824003322 58621203426772894 56367763211888074 306035298759672638) (.w4 169812885928750982 6127662224190078 316590631568344730 326594022643666226)) (.seq (.w4 142647823236661358 22451564706245906 67906591926062822 130537651917098270) (.seq (.w4 57070771863492850 53413907871636574 120128785829798978 182893960712630150) (.w4 340092142786117742 142647106027456154 53457450423091938 104360573610434165))))) (.seq (.seq (.seq (.w4 115056661383288354 126600086052083922 428062410397126170 382740781860327458) (.w4 104080962708640846 142647106027457458 29250602417196338 414827786719402237)) (.seq (.w4 382748706073682426 316590631568344730 24566466999594258 115344518702501714) (.w4 144330286600752874 30059134326088186 415528227107307522 323872896001314230))) (.seq (.seq (.w4 56508715120401658 24565514394996302 64252541333473454 94795071496719766) (.w4 353606665444854602 118149493101766458 16968409010220886 169669429990196030)) (.seq (.w4 429464880668680698 54116779218768602 25969693834289958 406110411532217890) (.seq (.w4 353613086655157603 121108545147053294 422577320401636990 144756819896640182) (.w4 53415754616606718 49778014 0 0))))))))
def a12 : List (Nat × Nat) := [(2719,1024077),(1013,13422690381),(1563,596747852771218716734165213200),(207,596730624397562479562193231888),(2418,8892235946774141444126),(379,170628674210501309382585863091157371691173870060158983)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 428065752008689133 382740781860327458 53457450168947570 124626922345532957) (.w4 105353690596188666 192646826314368514 321272854717997993 116747590284809569)) (.seq (.w4 3875463207784482 321237670437126146 20766864125691374 332358959780922830) (.w4 423551784404062078 134336142449510914 132367772062518918 76643242971701754))) (.seq (.seq (.w4 119006360734205442 53419680269271534 208928368601798974 340092142761739174) (.w4 145324137629421526 406110411640614830 136598400576824063 75835428342800890)) (.seq (.w4 130678415333854825 72422106099686502 400612986817420554 123500644353245930) (.w4 102112720994244230 208928432967197438 306034671315129582 180362030245686818)))) (.seq (.seq (.seq (.w4 182893548395761698 71285723304818 54116779152582082 53419680226550566) (.w4 123893794155867806 315185408483601942 429473509144342174 53419680226552446)) (.seq (.w4 75515805196267167 99853872956515114 122090808710070278 121108863149874602) (.w4 116886579666431750 188524241652482542 72410440645285186 144752662368290406))) (.seq (.seq (.w4 169521979459571370 227374475968061946 429464880438514694 70487212233434) (.w4 316590631541614018 405958915400208342 187260395181813014 316730621847078338)) (.seq (.w4 241861632223158830 57639678802996998 132368012414226154 120128785875538638) (.seq (.w4 145316978306002466 4726386181615534 71436071534766 54116779127023042) (.w4 139226144502784806 134056858246914870 115056395048789106 202881071775952062)))))) (.seq (.seq (.seq (.seq (.w4 51864880691878866 351354199927227934 7248605823045006 299850768808738822) (.w4 208928432874525438 169518367394431310 180923545680028154 382740781860327458)) (.seq (.w4 71285728280686 105345186233656770 24703026536318466 126981983015874082) (.w4 306037531867813550 54116779412107142 332604104952587046 144330458401019990))) (.seq (.seq (.w4 382748663010365106 405966946740276146 129691663722259571 306037342895416254) (.w4 316590631562456966 204002967718831218 328273307721870870 428062410429367746)) (.seq (.w4 316590631568355246 123502803625815314 25834724443358026 7252235129137382) (.w4 134202345582571270 11757956172813054 117868400266260198 180367772330169042)))) (.seq (.seq (.seq (.w4 175012248783229974 30047735088611438 99011161984401410 144752902967330306) (.w4 57635676040014462 51865919907237546 306038021677199006 405970391303401350)) (.seq (.w4 63968626666811111 67772541733381870 56508715120396978 144049237098958462) (.w4 321246131254267562 429473509144331758 183034444568275582 142647106027457278))) (.seq (.seq (.w4 405117285170654482 241865137240608342 16544327965937286 414552590682754454) (.w4 428056698228906094 70555745593982 54116779111032258 398366800507904806)) (.seq (.w4 26107150103159010 145316978075315746 405962458607202222 139550885656698879) (.seq (.w4 134336142698816742 306037832521292506 429464880668683810 54115903238771418) (.w4 325362282211648294 325317820565489769 208928432874523898 415531009959990510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 429464880437991742 340092142761743066 405966946740276146 129702259357680551) (.w4 32868081419226918 105353690596188158 306043884303222274 75511166527545570)) (.seq (.w4 90144042864281098 398361187001109282 267191158877389382 169530985625494902) (.w4 169812885928743958 307444675021931463 214702428140015390 144893227896614214))) (.seq (.seq (.w4 64249581896142866 99856840841299466 353332187159930234 11338406684992886) (.w4 169522013740018746 180368154582262266 382740781860327458 316590631535183514)) (.seq (.w4 53410673657188310 337674635968065058 429464880280183386 309459233436537562) (.w4 410042398320174905 58620769839554302 318137983685429434 169812885928743942)))) (.seq (.seq (.seq (.w4 54115379066639450 53410673680130854 410086245840268834 115338312636108825) (.w4 335875936636439990 306038841851186822 180502767734042146 382740781860327458)) (.seq (.w4 398402306741177086 214136240005123705 121394323914959930 204280806183214338) (.w4 306038841874521342 169812885928750982 54116585952580686 309424049064452902))) (.seq (.seq (.w4 410043025322353962 321939107120065595 56372753650747010 120413435046202626) (.w4 183323685074182650 316590631525618766 142639074699977306 121111636751920402)) (.seq (.w4 119000085681479930 318144104142669734 429464880437988702 99011801673175770) (.seq (.w4 26110405714839042 309415351821086242 382740017089021422 306043884390256638) (.w4 144578528452095878 123500648697766742 336865428498614178 413987295717039610)))))) (.seq (.seq (.seq (.seq (.w4 242146818241134910 144752490536963870 334753558920630270 169381241629901542) (.w4 428065752008692434 429464880438122814 54116586138571482 20584488818647846)) (.seq (.w4 126882733646872590 122377330052894094 180649247429174258 182471335930695714) (.w4 316590631568345998 382739475900990958 306037488934921218 242564854895980422))) (.seq (.seq (.w4 125192079824062638 119981356781209038 408493104797000706 325888655904016750) (.w4 306046757458349594 341370458568068438 415527801638552406 340092142761743682)) (.seq (.w4 169812885928742870 78745310403865874 251715902160964946 131672777676753262) (.seq (.w4 414829070701891250 118860696676013434 428065751835550202 175153385924669358) (.w4 105344705181328870 53414230075049474 87048680482909458 325888655904016750))))) (.seq (.seq (.seq (.w4 125471256998514202 306039511972389802 169812885928750982 70487173704318) (.w4 405958915233883586 257060662767951027 121115142466119490 118995932535393742)) (.seq (.w4 119981356781213218 84947540710328638 127025528573200122 169672131242036674) (.w4 429464880668680698 341364123449103066 142647823236661614 370820490950411758))) (.seq (.seq (.w4 83249885895133637 360501668821408030 132367625860624070 193456337322972002) (.w4 118862775732995650 428065751835550202 175153385924669358 340092142761747942)) (.seq (.w4 54116779137894042 258466027437499174 177832598364990738 130822185044879294) (.seq (.w4 306037707972480934 341370458569387910 142647106027457458 405969944817763822) (.w4 261573290506492191 123504690396859790 230262890 0))))))))
def a13 : List (Nat × Nat) := [(1368,72845196871486659757457424),(2282,653083523787636766),(538,628950013407299741271560929308),(1451,72845196871470167083040784),(2332,623994624996486945486686896156),(1024,596747853877888253166843314204),(2198,7416023505530624663581),(379,7516823611),(1836,8891835100017750949917),(2634,596730624397476894674451136528),(2947,8891835100017751089182),(1607,9298244442238971650078),(1756,111730992125115867969959392674473024630815641981333976460860058002662604636177)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251435170366297733 12464744740359478 180362030245686818 3875463207784482) (.w4 104085751427302478 142647106027457458 414833550430897646 12502841135401814)) (.seq (.w4 12459049824751061 258477057079843102 142650550939492858 16959226152131763) (.w4 145316960939224610 83364438126440366 325888655904016750 29206857915370834))) (.seq (.seq (.w4 428062410638568974 3880698729410478 340375245844185090 321280890509139122) (.w4 423560253811010293 72416127228905898 136449296495347302 428062410362392582)) (.seq (.w4 66922537751095934 316590631568345218 2040803119007214 169804214422405454) (.w4 227371791226568814 340383419040477102 405969966184733874 136035231787166455)))) (.seq (.seq (.seq (.w4 403005309172264826 119005355512108678 204280526635728998 428065752008696746) (.w4 429464880437991742 3880698729403098 54116779372380162 258474784792716070)) (.seq (.w4 199188535109554134 118865898174226094 142645332472563182 204002967901545386) (.w4 328274591877901846 306041556435281354 54116779455623046 258511970702664486))) (.seq (.seq (.w4 102111917704682001 174590186595621406 56371267631910162 220050113598131510) (.w4 180499503185210318 105343824820638726 117871355496695298 306044124840402738)) (.seq (.w4 95633427943851502 351354187009034938 34128851670860082 122100553776438698) (.seq (.w4 415527780222705338 180923214701730994 405962467438956578 136450323204964575) (.w4 242144752221097722 342625653951104578 280986121714601330 116754810018799290)))))) (.seq (.seq (.seq (.seq (.w4 382740781860327458 54115379059430478 11330997885543206 281029968947392034) (.w4 62701139115318369 136449296492075738 382748706073682426 405958915233883622)) (.seq (.w4 213581802411034987 27092784778643562 306034014435222998 105355116525334050) (.w4 53414230075049474 304599685527051442 145033922511176398 134337452425159702))) (.seq (.seq (.w4 58625146330877958 16546535567722050 123364824559062326 419187427553913806) (.w4 428065752008690994 169812885928743942 30053035244595838 104077187579183106)) (.seq (.w4 142647106027457458 405965860303865326 145033501806076915 84657810787474322) (.w4 428065752008691022 182471498902475838 71285890290770 54116865054418370)))) (.seq (.seq (.seq (.w4 405968965549761318 145033501806070119 138003799677016978 182338479694356986) (.w4 183034672194327406 340092142786122838 316590631570967514 139509556488116954)) (.seq (.w4 361628917037343254 106329755982698178 99572303489994474 127026305651777214) (.w4 242145538199329498 144330458410458094 180502767734039034 429464880438514694))) (.seq (.seq (.w4 105344211561157338 53414230075049474 258477078265667378 251615838313456626) (.w4 58060448202432189 321940515974220694 227374475968056670 145316978075309066)) (.seq (.w4 183175422562611118 142647106027457458 323775167104353774 323814165400980310) (.seq (.w4 361203294475587297 354170182441568006 77763688171775802 323768801947621462) (.w4 120401254382242646 428065752008692430 429464880437991742 3875626186904282))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54116779372380162 258466027437499174 58589658233773874 29206634511272122) (.w4 415528252856673750 169812885928743942 54115379066639450 258466027437499174)) (.seq (.w4 29250602273283890 27095842726815189 306037832478431970 382748706073685538) (.w4 251576148192333782 118999298680128318 189084000513887518 321940962532334310))) (.seq (.seq (.w4 227374475866082654 169812885928743942 70487026373710 54116779147863490) (.w4 251576835470205734 405965172963476286 415111447580541759 251576148237681470)) (.seq (.w4 429473509144338226 142647106027457458 242565314533502226 144893339593934286) (.w4 408494191418870082 415531100304639738 340092142786127334 325887315866093210)))) (.seq (.seq (.seq (.w4 53414174024738822 136165240474636306 429464120274787042 280995458929463254) (.w4 79175524333235474 311947183496694182 134195125828004594 16541076879648514)) (.seq (.w4 394567120052489526 136169449309150906 12038898771368674 145315019789241694) (.w4 183175435447513006 340092142761747942 316590631537412058 84939427507545134))) (.seq (.seq (.w4 280986812925022114 405970348589001342 414826403491386455 272399326628612418) (.w4 3880698772917598 360509021735682050 53414174024732630 306045348853911570)) (.seq (.w4 414871320303185798 83389502397024709 229757581421253470 318137910985952690) (.seq (.w4 120123120766496394 429464880437997090 88314588884570842 360509021713794562) (.w4 53414174024732630 132087723077865490 306042243729534478 103659853196930322)))))) (.seq (.seq (.seq (.seq (.w4 353332427514514830 87193430588065298 405959877509457942 204993521380788655) (.w4 63274470005870458 275778834645456450 134195856013984514 229759702959587822)) (.seq (.w4 10919948034448098 183174237379825322 180362030234013022 341363960283861026) (.w4 72138341570642030 54116740493150338 325889334585140006 53422940235567010))) (.seq (.seq (.w4 183217414432563706 429473126617785813 183173824988646738 382740017291929062) (.w4 428061645866083374 405961638395315694 229763916338474511 414827777992104110)) (.seq (.w4 3880698772917598 54115379213041666 53414174281376550 130538373755375634) (.seq (.w4 280991735306458198 276342213079182610 120409234404219266 140818858976161710) (.w4 142649124746495470 306046731742285438 272444982303334194 128992919802284485))))) (.seq (.seq (.seq (.w4 118149458639656594 96343123811444182 119981112243458046 130535934169516350) (.w4 325888655924597846 53418451864195090 54115378978556670 120405274532193766)) (.seq (.w4 428065751835550202 142685018009841582 53834127460473533 122525046868487270) (.w4 56369717066141054 405959654235375190 253682073758903399 142781641847417594))) (.seq (.seq (.w4 399907645602865778 135323460960192962 120413731417039054 382739961289709886) (.w4 415527801638683554 145323884331992662 131813764070314714 405966624725086086)) (.seq (.w4 90150365331762843 120403491904488978 143027048847716230 121107183943100750) (.seq (.w4 53562294615879278 125891424995585570 142642626461510966 72703976163578574) (.w4 395871759604582138 54116139311636277 389129026 0))))))))
def a14 : List (Nat × Nat) := [(619,1188556033426011492433108885679),(1013,917581),(2982,7379134520982832922653),(599,1096880768643479246943045124173),(2812,60453190779140698341236765),(2968,15046659729070507853804161104823770216804759616311049667792856068867596346)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 87048505611332369 84936992293981958 57081861398398994 120413348893099586) (.w4 142642626726137890 428057093426057182 407271496046416590 186557138085549877)) (.seq (.w4 66782710711780914 118721578387965494 57069062280511926 125893379286434922) (.w4 299287333910945394 118853331124159202 180642070413389346 142638443186163746))) (.seq (.seq (.w4 382739961201362502 130254450402994386 169390630501428534 299325842592834042) (.w4 240876577425133049 66791777499941314 311528913777788418 142650125406510894)) (.seq (.w4 382739961201362502 130254450402994386 169390630501428534 406110411882439162) (.w4 408501913830594455 72701154135181646 212447368562151306 120404943904116342)))) (.seq (.seq (.seq (.w4 428057432504872878 405962454510543354 92122283407617335 317583649434043958) (.w4 72418008475699586 277045720872192158 262127298063175430 279162740654417270)) (.seq (.w4 118018758503760194 169521979118398774 429464880378752546 428057432504865498) (.w4 405962454510543354 329960727520259383 21885343131176658 56378045262269766))) (.seq (.seq (.w4 407230878319445590 428056745335009198 381894603369852178 260858577576201342) (.w4 85503240601406890 169523486729771370 36102861969490622 227928728331550926)) (.seq (.w4 142922594169335094 169389247684226950 405958498489533426 245517856495666163) (.seq (.w4 306038837546123882 142650550939495970 329960727520251603 138700709769840922) (.w4 260160898719745514 133491889524382394 97039655947797490 39621968806608902)))))) (.seq (.seq (.seq (.seq (.w4 42292034038072426 297026471576800662 419620931586687714 180640232169341414) (.w4 125891772888581698 169804214387285746 407230878540697250 428056745335009198)) (.seq (.w4 419656395123655358 98874680698153989 387803792058157574 317578508413897414) (.w4 72411806545019626 142931724995864750 125891772887935614 145324137750666994))) (.seq (.seq (.w4 227933701920592602 120406090681101622 192295400362291078 43425171258148102) (.w4 260154619514661638 43558276382000274 274371429396055162 297026471336678190)) (.seq (.w4 405264161230619390 169662669328164454 169812885928743962 143061248312683134) (.w4 415532603760910842 281100317427961814 317575793967306898 135321751563217682)))) (.seq (.seq (.seq (.w4 84936991988067582 68481593660213266 278734437588469334 142642626461511202) (.w4 407230878612131806 428057093181747118 419656395021685454 260332109096230117)) (.seq (.w4 42295457494018197 135327038728908602 381197084642714054 92397045268028702) (.w4 90144077215500830 64670544544204290 63826415976253214 85649982324411058))) (.seq (.seq (.w4 419612796576277298 169804214641430178 382744939121807318 169390673707604302) (.w4 131848231448677726 407230878551320749 339952199950872494 125902364581236702)) (.seq (.w4 169381920307749922 182018445586670074 64143066759763122 409620155790601221) (.seq (.w4 26111986103296250 415537108888790462 64107577452989106 407230878595876774) (.w4 85642500543162594 317437380334129118 131810590073882178 428062410396864470))))))) (.seq (.seq (.seq (.seq (.seq (.w4 406110411594608558 380067216227476275 135321463946421058 76634339198051122) (.w4 365286253472450050 317437380057434802 368243480235804226 227928384738239522)) (.seq (.w4 169381241713274166 382748706073682426 406110411615309210 127028049764585439) (.w4 341371841264422382 429464880529607958 250173004079108826 142929298213373142))) (.seq (.seq (.w4 142637966317136510 409516076020084258 149256648389103737 150101094873108622) (.w4 320111963627655350 152212118545436798 382458640905216102 147288638551822438)) (.seq (.w4 180360599676065782 59467170275464206 147009968166471642 183315030452539462) (.w4 145456637570650078 429462166008828914 259459443712437522 132508359028312430)))) (.seq (.seq (.seq (.w4 56369815943188126 153478906265415030 154604840533430546 156012258367836466) (.w4 157420371987337566 159390056875495814 161501179332334018 163471564300685822)) (.seq (.w4 165441944973939250 166990113182257770 163195737210688146 96621407732961950) (.w4 94792339897520806 353608069855777014 121114931942852634 172905146652239494))) (.seq (.seq (.w4 297742919260246830 53556552344470538 169381241693340578 382744939387359674) (.w4 182330353547154510 169523645665973270 165582832796242514 429464880438645826)) (.seq (.w4 71698072670938 118856406084298178 405961638497288678 21184768501198102) (.seq (.w4 118151202502548154 97046012357970366 42295496089603230 25966820763307414) (.w4 30053039539162454 112804118743023618 118857170750211586 120406090581475814)))))) (.seq (.seq (.seq (.seq (.w4 142645950987308570 169812885928750626 353293795661652474 425950377363967374) (.w4 180364430891494390 142924101702848546 396004461196149222 127163835154763245)) (.seq (.w4 428062410354658842 278734957544942206 429464880657010646 246267504293909210) (.w4 346566750296678745 68470860531437134 215827795380866334 306038841874515542))) (.seq (.seq (.w4 145316978306002466 182893960445498074 71436056330414 316590631525623234) (.w4 405970391306145758 22453344126404507 69035738919020154 307447900300184862)) (.seq (.w4 274371468116824934 101405086312106830 361068582694102842 132367651632785418) (.w4 165026789216421786 169523473827824102 428065752008692438 169812885928743958)))) (.seq (.seq (.seq (.w4 182893960445504126 71436056330414 54116585837503938 406110411615576870) (.w4 359234107953812051 419049034916235914 360642496446670658 295491188135234930)) (.seq (.w4 72411196785364462 306037454560628182 175159484820426070 54115692491248706) (.w4 145319963019387686 121531857202130862 32727403947950422 142929298213373006))) (.seq (.seq (.w4 405969966184728050 410187254761821595 67909890551913582 57075638069692586) (.w4 194571298011156114 53550981572789314 169523473830314914 428065752008692438)) (.seq (.w4 429464880438122814 182893960445498074 34973684627603630 59471967618663502) (.seq (.w4 165019066930759170 351598541984574742 87892230177229594 360650832754969286) (.w4 54117006852033970 353297300089414438 96936671188421314 0))))))))
def a15 : List (Nat × Nat) := [(1849,145080507332767508115742877),(455,1341995918884242657217411784844),(1015,1638477),(2813,8523456559),(486,87420905979981),(1172,42334352031773),(258,53331481575453),(2565,9408979012004399538253),(688,145080433419677225813532779)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 423703143097764545 54116585896226734 52146836603872038 83364708684082722) (.w4 360501668493461930 361071924522323438 322503830890285066 169381241875664326)) (.seq (.w4 341370458568073722 415531787578052574 165019887374635042 131211031153804298) (.w4 36389147148093338 142931982852887122 56508715247506003 306037544643529550))) (.seq (.seq (.w4 122523664175533398 3879027646598450 145316982525462554 182471498897494746) (.w4 121115399923107322 43570933769903718 429464798982373378 7436291722121182)) (.seq (.w4 38354936512584897 130959838660341082 255515767097069190 169523473770289142) (.w4 183322259145040378 34974183149737038 316590631525614670 32725175115645414)))) (.seq (.seq (.seq (.w4 250169241443698162 340092142798712354 7390438405902302 132188776163782574) (.w4 324474280407279226 101834583309617538 35680992838225502 54398434427864642)) (.seq (.w4 346991973688740486 306038846244724326 145316982600969762 142649124769836974) (.w4 43558671575225202 165019066952646658 139513671088417782 332499104563799186))) (.seq (.seq (.w4 12178094267502166 232008711320832750 241859278619747566 306038073039457818) (.w4 180362030245678422 382740781860327458 3880698543412302 66931054501495638)) (.seq (.w4 142928581004167934 395969276824060390 112666429678136594 122373473160342198) (.seq (.w4 85650871719503494 169381546653845062 428056736872338134 169812885928743962) (.w4 142924488013057434 142650125354994994 231974859453312278 97044672351898910)))))) (.seq (.seq (.seq (.seq (.w4 360652280184118502 180362030245683706 142642626726137890 70487173698642) (.w4 316590631562454466 324439389311799262 12184493774152938 232008363268449518)) (.seq (.w4 140677017485250570 428065752008699430 429464880437991742 175012648212697818) (.w4 70487026242418 316590631562454466 415715745431490526 113648461862079209))) (.seq (.seq (.w4 132508371938908610 306046353737846214 145316960939224966 142649124769836974) (.w4 70487026242638 316590631562454466 250172969595768798 96336913257246247)) (.seq (.w4 132508371938905246 250173570801274546 382748663010372598 54116585952580686) (.w4 396005143842071334 70726156564769533 316590631575292034 142929925678499850)))) (.seq (.seq (.seq (.w4 41176303753211154 258890344400230882 145316982360313366 182471498897633198) (.w4 124635726879458210 142646191505477146 142929298213372014 380593226270319098)) (.seq (.w4 423552441349385462 126881294761535502 169804214641428930 66922537594065982) (.w4 127025244820015234 124624804795198078 123921263367498742 286624958294200914))) (.seq (.seq (.w4 340092142761742294 405970391538667486 360787000408052799 145316625832815010) (.w4 38774245354050266 127028264181498786 3874634146065022 306038030284685314)) (.seq (.w4 405970391306284934 51024823625886115 352644982845190 34132670261300686) (.seq (.w4 407928866314987954 375005317982002602 72411196717736962 124626832070610370) (.w4 306038846169617102 145316982370807686 122523663935025070 40322473709872614))))))) (.seq (.seq (.seq (.seq (.seq (.w4 316590631541605590 53551613267874386 3874634146065954 405961647016968194) (.w4 129697393154760659 429473509144337122 142928581004166810 140921209171415634)) (.seq (.w4 20627708228602282 496792554638742 39909225017443534 241865742602667466) (.w4 188530215944126810 67775251829041286 127017793055033070 306038073044700806))) (.seq (.seq (.w4 145316960939224966 182469892778169050 340092142798700654 54115902948181870) (.w4 395969959469982502 429468243496346426 404738221103853090 306037648052129381)) (.seq (.w4 286623979079806854 353297300333206622 223852319291149186 188521471288348238) (.w4 169804214422411582 340092142761743426 317295006172645230 72411342709665314)))) (.seq (.seq (.seq (.w4 136025465102468710 99021173572704226 428057432666867202 395974263132069842) (.w4 361068591351016722 54116586180780538 255517656943108902 60599305602051310)) (.seq (.w4 122372889333663570 57642702432832126 336155375783184394 306037647837826662) (.w4 175010805895344006 76633720671114306 165024366675954430 365003683555650550))) (.seq (.seq (.w4 317298420617121054 3874634117095378 227365774294056962 169812885928743942) (.w4 350616248604241442 214282977485857798 306037343073013290 99014168307773318)) (.seq (.w4 118161205659633154 286621578214965594 70486988627038 180362029980132802) (.seq (.w4 415532616647118882 405969635460843906 261000423141714935 101834364232075918) (.w4 42018496456101234 144470963887867086 181071842197181142 43563821234195866)))))) (.seq (.seq (.seq (.seq (.w4 118160260808249938 3310898122260826 415536181365506986 180362889052229590) (.w4 70487013920802 404693261386458562 395967133369829102 64223564404436910)) (.seq (.w4 350649400093248522 62429160175635122 118152688566077826 227362419783434334) (.w4 175012248783229958 99019201846509678 165019066930759170 429468243496346426))) (.seq (.seq (.w4 405969635472256546 63968626666799199 62419144171792110 96342251862690178) (.w4 404690748997832130 428062410396863838 183034444568276910 142928581004167934)) (.seq (.w4 405965082941002322 43278059971973999 230320943520222578 118154952176241386) (.w4 33014080192580274 132367393934741086 255517657105503086 428065752008692306)))) (.seq (.seq (.seq (.w4 429464880437991742 142641183573611226 43558370928038990 99011801934528514) (.w4 97640994380645890 127019365012024645 69747105755505146 295622803289474562)) (.seq (.w4 336865557167014150 341500312468655378 11338973664849798 339251278468031522) (.w4 99854908052802842 97611814191703810 145316982589296598 405961646858383278))) (.seq (.seq (.w4 34700622471081238 68612985288199970 230465383491247102 242143012806922026) (.w4 54396999966852674 121389676773837590 312375310161487206 298152715141980914)) (.seq (.w4 169521979098996946 181062341556380154 382740781860327458 9218492322745754) (.seq (.w4 340092142798701646 54117006785841614 339251317143708454 26110457262712158) (.w4 97605801522439658 339295293558828578 322544980945606289 0))))))))
def a16 : List (Nat × Nat) := [(693,630814),(2410,794701),(2291,5352525977702622959417912206761453754847395856)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 402161249483689409 382744939146448222 316590631562448282 118158564263005466) (.w4 145315818582123902 341500312368787374 97611719975710598 114073654225244118)) (.seq (.w4 409627036328202266 136448987357843178 13733585563226118 309414389975416834) (.w4 193023846949526242 118158783053629082 429464880585975166 428063492595192538))) (.seq (.seq (.w4 142640423321415202 78086510872825822 335739537114082681 325458463687647738) (.w4 402163263633826394 118158783053629082 429464880585975166 428063492595192538)) (.seq (.w4 142640423321415202 324445028594946014 214283617439649086 297030173906374002) (.w4 169664211586984974 182471498908115450 11057335431400190 59473861878943030)))) (.seq (.seq (.seq (.w4 337703209228502530 169812885928748458 415540497830183654 142923272465098078) (.w4 405959667023415682 136588672543263107 78048869484667838 337703209308199650)) (.seq (.w4 341509786932815274 316590631562447574 429464880402862046 120410261081370502) (.w4 34704479444898522 137012280704173522 179520607337256942 104649642097839458))) (.seq (.seq (.w4 78464643794536334 141939755059710794 56930618590827382 54255961871027126) (.w4 379500275930303486 405962467152696266 386817667624773935 121539300609560278)) (.seq (.w4 54818928965126142 53692994726204562 405967152981672922 6974006835064167) (.seq (.w4 80163446915110 323354187283242742 169800546386379090 320671915875281651) (.w4 386822121534985242 408916451393735934 140107938597896906 69181265508108766)))))) (.seq (.seq (.seq (.seq (.w4 323348088310147738 55523071705681174 355436222694752594 101967641154620718) (.w4 53834844687111222 91693632777946614 54255961860155094 405962467152701986)) (.seq (.w4 320671915875281563 386822121534985242 240172786748424906 218928705970308926) (.w4 93103408491996134 355435501117312138 379500293110696766 405962467135393166))) (.seq (.seq (.w4 141372883789193211 100982771057238010 121107939562294098 103523742397436982) (.w4 117877514350955918 54255961860150330 379500275930302982 405958399795724626)) (.seq (.w4 141946322064681263 323355699208196986 142050630740808762 201332585754460786) (.w4 139826923431725078 352060228205479646 112944138824787670 61996558035650058)))) (.seq (.seq (.seq (.w4 54679411231491578 117589146139166222 169802882910981446 193584880220613906) (.w4 15975008619140122 118716351362834234 100985532663801386 91696029525547082)) (.seq (.w4 61859505691495454 112944924803795786 53834844567963146 123360035996763638) (.w4 25544217306532562 303641936457174354 117868761342738914 103516148735477218))) (.seq (.seq (.w4 140070874375590618 182188387437850406 120131027741115914 323344897322713826) (.w4 169801396865664014 235255465821504703 353895081184924538 60729018929185982)) (.seq (.w4 52988443966775734 36532697726386658 182188276012223870 54255961855821762) (.seq (.w4 123356771578882594 46804471671526106 70392398028430 307306728975434602) (.w4 240169041616768438 24700221736814398 141655977950645646 349813693989201990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 357687172423165946 142219606570505082 112947394541455298 54961045122516490) (.w4 11895945219343894 69916529596631762 104647241263028177 141232464115472674)) (.seq (.w4 89725708987470710 54397085899491082 169812168887305734 320671915875272511) (.w4 386822121534985242 25122004705944550 329118522078237402 376965365058437146))) (.seq (.seq (.w4 138421863192265154 133218604903893994 105064166533826382 353747106713377662) (.w4 117035026400094538 100985828846669102 378519030825687114 176277400086055470)) (.seq (.w4 117877514279651134 101266200056370246 54398486058830422 61996558041286150) (.w4 90988424801880582 54679411231753730 123360035996763662 103516148735478482)))) (.seq (.seq (.seq (.w4 278838140973165846 386822491045176238 121107939570945326 353754352252816822) (.w4 175291653535508342 65236140279531930 54398129647985638 97461073964238342)) (.seq (.w4 405962467135393166 142075166784653119 109284882585689294 112944400778334050) (.w4 61826860984111834 140245600902252218 357695122184015014 54400599326135158))) (.seq (.seq (.w4 103515397303633414 303641936457174354 117868761342738914 259489926411257314) (.w4 303226836829278093 52988444185133794 121528812024037858 54400599194280934)) (.seq (.w4 123356771821618694 69916529252566978 118995163483808181 417929835195076486) (.seq (.w4 141940936227237302 353895081184924538 323348088234641346 96618023239879958) (.w4 118864390345917962 69923736331813202 359804092911919517 70388086277306)))))) (.seq (.seq (.seq (.seq (.w4 349525278242571110 21044494755271386 353750259100225242 42578877723774390) (.w4 24700221736813026 349525836898176954 93250129095370454 175293895518529462)) (.seq (.w4 97462843269779434 105488307658624434 54961045122516490 405957648439117334) (.w4 76378542281434 183459560613942770 25122756328623458 197009692611642686))) (.seq (.seq (.w4 168262179268012501 227084118839202838 196969319970049990 139823461358313874) (.w4 176277387172583762 196545458160996270 75511222447580134 54255961864078930)) (.seq (.w4 379500275930302982 101686561386857486 406110411640605550 92538465792989523) (.seq (.w4 100988934143148034 25133446499598738 54397867579614182 36521741506381318) (.w4 244008802426883470 181490489716055353 80154984128314 117877514537082690))))) (.seq (.seq (.seq (.w4 175299217000563726 79557405105132250 181481775193065414 88738884459234266) (.w4 117877514248325590 53834531040990266 263297045527332342 172192319181757865)) (.seq (.w4 378096801089131554 349806723160548326 181521357862540150 79730512390334129) (.w4 25688764262057926 140252941051432270 239049828983842578 243972698949879990))) (.seq (.seq (.w4 349805993184005374 175299457492781606 89725708962830674 54255961864079958) (.w4 53692994731575522 379500310291089606 102952575959499090 78472816175459602)) (.seq (.w4 123498715974930366 182190251697183058 90284754540497846 54116341018985978) (.seq (.w4 169812168887305726 376829772849383963 169801349812388554 72834989733878099) (.w4 121111568854746882 141938135888766678 172986290 0))))))))
def a17 : List (Nat × Nat) := [(1206,77),(2748,23020189713625762775835040242011519138770947547150),(302,132063191458303257239310865068903399956227471799309513023910289422),(496,23295492520636501255349021702751527308947689283601),(1399,1544918651252741734293975207916692090032991569711823298570),(1733,849336239389014551404243811582445889716008351249477495051674533896206),(1289,103678639548372110364734449318507762236215234705152790587557281821),(646,12756615662170006275260191403545959353047702290830530015633425),(1620,2576175533993355379811260582592541),(1319,12203143618174474468588999940247166030608492440610273987036879391985762333)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182194546448077981 379500293110696278 91027152849928530 196544212560978913) (.w4 90997452936384450 56933873984676838 118864390345917962 143449462934416658)) (.seq (.w4 26955517677479782 16960484684792546 117877514218965530 54255961860150330) (.w4 91027152849938978 22307031758085157 244819984306212674 78465489917775126))) (.seq (.seq (.w4 406107890470421466 300094981873151250 377248196893672734 224406605939150702) (.w4 74386692591652674 118717549747442570 95633427697179438 54960465301931530)) (.seq (.w4 121108948889437718 34695512541826446 406110411783606258 4574558064841434) (.w4 74562798027386 173886469319629290 95498449764815854 284507681148572450)))) (.seq (.seq (.seq (.w4 54255961854904418 121108948889436498 143625001336507790 169812168912085990) (.w4 287034204373555435 137430838135565866 179513580696443190 95633427697179438)) (.seq (.w4 121108948889436498 143623665649126798 244853227622310886 391332103593991993) (.w4 6123487366021250 343054751069441858 172335968741037038 34698639432945014))) (.seq (.seq (.w4 88736968596065862 75507739181386198 11893973526579870 122093467100056410) (.w4 78464721157423886 118581201760488886 66686774319715034 245798236014968865)) (.seq (.w4 169800756807017370 138978907787002055 312935318175023110 253544849780837958) (.seq (.w4 38781087401055734 216243153114300678 177403798380422678 117870728354008490) (.w4 60308842090530914 91694169646106338 121534691927068046 143624245446773398)))))) (.seq (.seq (.seq (.seq (.w4 105485593011231286 142218352327329290 169805339837008750 270681285113490710) (.w4 21603885463710186 34700958714109258 377569761120691174 86207585096368801)) (.seq (.w4 301114485747680650 323348663924759894 243128251538838234 60309653764513930) (.w4 169804119928407778 79731431757617183 137430855390398406 128566210514458654))) (.seq (.seq (.w4 24277708529150442 281274597327175690 46097564204081050 9219012038165582) (.w4 118712284028666030 79026541510204614 118854481857022210 27517904970383698)) (.seq (.w4 218920734735142806 175299216978283094 121534691821430546 105489952463719062) (.w4 118574454283634186 93242908993067110 102961054161241594 323348719724209870)))) (.seq (.seq (.seq (.w4 81175528665060410 306878774313422405 173047838175462462 46103044741469002) (.w4 137440626361827438 75508744359054762 175290197507115838 257905839040826766)) (.seq (.w4 53692994721353086 182194546497097674 405969678447219490 81566563713848099) (.w4 206961123171568966 117728904030127390 73817025332183042 116887743377118190))) (.seq (.seq (.w4 66641676897818626 92678554595822870 357688611018965330 117026947536981362) (.w4 349805993068795982 53692994837222262 349948147924667786 93242908993067574)) (.seq (.w4 102247441050700726 142220585985313646 182612468325753830 379500310291090398) (.seq (.w4 89273432877372122 348545325671712654 82122461275818198 349947421983444802) (.w4 239049828983842578 117871969455254442 54255961864079862 53835334218221234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54818928972727798 93241706492406306 349524694432157590 323348754053010298) (.w4 80049628758217786 80154840334533 117025663567070038 121107574518388814)) (.seq (.w4 357695002121801622 143345523657216890 323346512032370634 54255961852548154) (.w4 69916529596639778 169803407103043109 321383883972847143 11902185717049622))) (.seq (.seq (.w4 301570435067478958 123498733353111545 121116044212117882 175293895749084878) (.w4 323346512267644874 241683585561334842 33853501561183962 377669052163752826)) (.seq (.w4 12041093335033966 378235081956199726 182194546478222366 122092569430133566) (.w4 218920734497901394 379500293110696534 349526902038006474 405969678447219578)))) (.seq (.seq (.seq (.w4 376829820198365999 126462050028684606 357688151346850606 175299217000566270) (.w4 125754299847740814 405962467208668134 92537142887360439 183882472970979698)) (.seq (.w4 191616583850727398 375702330800410042 209216878807158274 121530654533687366) (.w4 89725726011624726 60309460533971530 53692994721351394 97180908650302430))) (.seq (.seq (.w4 25124753469279666 103515753636236778 101265972579207726 122101352578090506) (.w4 182188516392642254 406103204905427942 12033848015226595 103519099328726754)) (.seq (.w4 54255961860148254 175299216973179426 125754299847740814 169810695529767910) (.seq (.w4 170233920421473554 25122481381517782 372747070457746138 72834989619747066) (.w4 61998723012693482 121108334947017742 175293895749084878 323346512064744966)))))) (.seq (.seq (.seq (.seq (.w4 54255961844159546 406103204638042658 634346333646098 264669536376529446) (.w4 71427474785378 12033835130097210 224550972802935186 78605656186883238)) (.seq (.w4 323348711326157410 59603964898645050 36524953839011338 406103204641051594) (.w4 93386274209901842 54255961852553818 141910215307626082 169805339699261034))) (.seq (.seq (.w4 142221912938155175 97464187787618906 105485588812866534 57502845422994954) (.w4 81936520155866 301671646237365358 229191354251685226 411307394991729814)) (.seq (.w4 236516201899035990 93522459915519414 182048285641739118 117877514298134466) (.seq (.w4 105484566524531770 53834844567963146 57494839906862582 169803505750846042) (.w4 372720607030750486 389354575877581670 177123547309217870 175295819752482518))))) (.seq (.seq (.seq (.w4 182194546477051306 54397880456513182 57494839906862598 406103204592429658) (.w4 76194176675090 376835094163821282 354448131118533274 109848528201387910)) (.seq (.w4 177158495477894514 240029713029992365 51445172123536714 235247043393039794) (.w4 176277400074916730 36533930599720654 182188276012223870 54397987806841782))) (.seq (.seq (.w4 381472538100827654 411352887376807874 349813693948958797 142219606570505082) (.w4 93103408683363754 57502845422994954 218613057061717954 231868347438663922)) (.seq (.w4 399486000226050162 182753201480992662 112943881016117750 123358163088115210) (.seq (.w4 182049320730561234 53692994716636218 169812168699882018 424676163663863919) (.w4 292104322847287414 182188276012223870 292147422883415562 0))))))))
def a18 : List (Nat × Nat) := [(49,85405697964176640801987866747130224654),(2441,37783101263992824459927569),(2142,23928700352361521776469629097090457617),(2777,345748155015781574246193536014964845043741),(496,41874880719721264806242989939857014813),(809,149916210503129733387911240),(2710,42374254045419550085410139775200509981),(2922,41874880719719450458282876163198271517),(2075,7040630610788465967930845764893395046012832085827158154235024210628157456)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122514116173701229 169803407183651854 292103507004399727 379500293110696534) (.w4 292138815783503458 284645481148518341 31174554157654030 9640816453025814)) (.seq (.w4 172619784395102138 268324171495969810 39478014518955442 36531246126792706) (.w4 168398702562874074 47359417077144422 25128563011296714 117736772531850490))) (.seq (.seq (.w4 399486000026950310 182194546494867350 54255961828297206 324752868989020706) (.w4 121107583105314218 349525265493075786 226846035848011886 364440518883479429)) (.seq (.w4 349526906218414422 323348088472676170 69879738639389754 264349102939909546) (.w4 7253806807842818 25122481381518182 169800894354498534 226378782010808623)))) (.seq (.seq (.seq (.w4 141232154844141938 116463009956826494 364411451410820370 169809647399273214) (.w4 182047624333265207 323348724021792142 50746332569244378 116048858957029518)) (.seq (.w4 139823461358306622 142357260186360098 54255961935520742 379500275930302982) (.w4 169800894358818050 12033848015228131 169809647752122302 264095209200331679))) (.seq (.seq (.w4 169952042911466846 298861831357928230 117877514298137474 33847849167293746) (.w4 80154874283106 175299217000571986 169805133702958478 371339149926968598)) (.seq (.w4 67908305916463338 232299561885568862 190773326951029006 67063979794173878) (.seq (.w4 53835385782340246 122515692425250294 197389745684810990 216811570566203978) (.w4 93100814275512878 323348642383465054 175439945899912094 117169308763360626)))))) (.seq (.seq (.seq (.seq (.w4 292104198504125498 59614878471103502 69887744398263818 190817238829051158) (.w4 20055510897197633 40181207949443458 349099737364762550 119136687038730078)) (.seq (.w4 118292279250718006 83391027272945458 25686865879566654 182753201461079534) (.w4 54255961844156514 53692994733148970 122513656554261470 406103582614556606))) (.seq (.seq (.w4 50745387953663250 141512770795940318 138425973475974234 133215761633709322) (.w4 408351701619771090 198376377127344898 190773271380428430 323348707061213690)) (.seq (.w4 100558982152000582 106891760986033150 54115426192000538 115617579737220606) (.w4 101967864512974206 92681659938968498 57494062366266342 392871548541405898)))) (.seq (.seq (.seq (.w4 121109962732014990 116045337134311126 379500293110695582 411308937120784494) (.w4 406103582549544194 267158466818026770 343752348247731078 364168797488873474)) (.seq (.w4 115616214148907734 121107574518393758 175436557382788814 324760668692616054) (.w4 54396858337666022 117167586509129222 406103204910401474 205276185141685522))) (.seq (.seq (.w4 71552046531798 389494699177092710 197384694687924710 141655080420314510) (.w4 238482524054693582 292104997309191034 117165713933012378 182194546474026946)) (.seq (.w4 54397880456513182 169812173182273030 172199688305487122 264242694005526470) (.seq (.w4 221883196988921658 349525248315559298 52988444011995250 141242772317867910) (.w4 415389070114357586 121538462835871222 105484682476588310 379500293110697098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 103936402563467986 182194546489231810 381516535550511042 367259902636919925) (.w4 239748676122388554 54255961871026310 103937609530157602 353854658240383426)) (.seq (.w4 212167190774754898 56933874057948730 54255961853725270 391991970405886498) (.w4 123083401313191286 311245265704396382 121108321839024022 353895081358721738))) (.seq (.seq (.w4 77623998742597510 381472701005236858 121530946607712706 76777859842778086) (.w4 69887744398263818 169800894335487410 52999468364967186 378238681159765246)) (.seq (.w4 134759841010354774 323351077667543114 122092882946100526 175299216989424162) (.w4 379500293110696766 405962639163198334 135040259528763903 135471298306182926)))) (.seq (.seq (.seq (.w4 123359855265786366 134756911864679122 182188404656511050 349805812695111774) (.w4 54255961860150134 323349733498628642 218823999231824602 218780224633902553)) (.seq (.w4 91271592041977950 175293895749084878 101266183007971930 379500293110696534) (.w4 421414867468617666 349528233371307038 57916648373429974 142219374642271098))) (.seq (.seq (.w4 121530585824438874 116462614688375782 54255961871026774 169812168598956578) (.w4 53839406167927387 54397382418171382 405959052636259846 287741387880045091)) (.seq (.w4 311244634308151962 97182948915223070 349532369369763186 25123082852181834) (.seq (.w4 121529976112484230 96619504922986630 142357539315977266 117873644473356234) (.w4 379500293110695506 182194546480447826 277435958705066714 370078724164358950)))))) (.seq (.seq (.seq (.seq (.w4 121108321840596286 353895081362788230 141237386342238362 141934768768622078) (.w4 196543740052576802 56930657054166398 135189938995136010 142357539315976130)) (.seq (.w4 182194546495793754 236481349593666266 103384357585095498 105484386102487002) (.w4 77628306257806858 7257765993884946 47227939275742082 263390989332710122))) (.seq (.seq (.w4 141234336726974806 122097087992108086 54255961837343690 135179996145453574) (.w4 323348719693399478 405969678447219770 212030524848253891 51440666647667686)) (.seq (.w4 82272401928590042 71101228715830 191618318816583822 47223897722261050) (.seq (.w4 406805977250726602 89722783852602334 379500293110695794 323348723903693838) (.w4 97182931582653498 405967951825545034 26251807855448794 277474479135852290))))) (.seq (.seq (.seq (.w4 25554967686217730 323067214530551102 353895081133542786 77627679274249154) (.w4 135179927595060482 323348088333078478 381471094991819834 235431022857753306)) (.seq (.w4 320670390849050917 245947271378704262 100984561902619898 47220998968773934) (.w4 51439915122492106 135885844031803126 121107449936940310 101969660020984354))) (.seq (.seq (.w4 182190737058366478 54255961860154342 175439945899911714 294047603715805914) (.w4 379358701194248194 177966232712708810 143486145149865386 236235190885619730)) (.seq (.w4 198521074625349230 101262965946000358 379500293110696534 97182931883984834) (.seq (.w4 122095120855796258 169806963196896974 172482258764803346 47223459838632590) (.w4 36524975564456650 109430261988037338 67864598 0))))))))
def a19 : List (Nat × Nat) := [(1611,23204148560768774578526488357818346709845570609181),(1608,6110749953157732564929381211892790717166919744),(589,2576175538829316912690107749998608),(2791,190083635843121683395313302163349582922619054182342672),(496,5111679775356378162206417055105053),(2710,5172638433278753640987677790814237),(1506,21104030036373592251293747351199653914),(1672,5111679788957568580780123234746397),(2525,343039022855956601293775744405314742763549),(2748,63140926262687323866168354301425197060),(517,133594974023525601111285919)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 370081030415781621 374714574463241982 323348526403223890 169812168582958450) (.w4 370077495950084119 388087457528217938 421582807938835314 177966232828587654)) (.seq (.w4 239748525673355282 72842312534133638 323348088531650010 53974478368869654) (.w4 101263189186119778 54255961845860950 121116250303703586 175299216972778186))) (.seq (.seq (.w4 235388803276540754 386784425901888218 25554400775842286 135887463119527230) (.w4 224271211758554878 323347001683024506 93100676838528058 69887744398263818)) (.seq (.w4 121109962732022362 175299216972778186 405969678447221282 143352567372229211) (.w4 224272397020106246 97182021350919954 175439954701651314 323346512166851446)))) (.seq (.seq (.seq (.w4 54397880441705530 405962467392423430 33156406991685571 123501413213995746) (.w4 220465793389636722 182048251351471006 178247754980989590 54398486064210918)) (.seq (.w4 182191922253071878 123358047123606022 54818928992397046 379500301700893322) (.w4 405962467209188422 369655025725643415 137012173328556766 119840580638935486))) (.seq (.seq (.w4 369368963555200718 113507930788923566 118997856753094594 178669954767329394) (.w4 239475636457377138 323348144125978358 112945229747000390 54961045122516490)) (.seq (.w4 54537445420893718 90288658836164014 11903899195344378 239512409799986482) (.seq (.w4 393901434474928401 7249439072393589 27524046821065722 320670798868284751) (.w4 300271624356169038 211121296450406 30048375062724610 27514696827733454)))))) (.seq (.seq (.seq (.seq (.w4 172058183295599951 33152880491175790 225825319647121346 362332930865303470) (.w4 182049320798719334 111256693415153038 90290342292817418 11903899195344378)) (.seq (.w4 169805339837009398 310827944127999250 169809647505182658 300273956468070775) (.w4 30048375034413062 52284799421326602 71285961958987 118716407494410882))) (.seq (.seq (.w4 84944929221840058 26952824921591686 412855808076222158 121677422186404214) (.w4 349526931889787862 239469180997543754 90290342307368242 117873644469421562)) (.seq (.w4 379500293110695506 182194546480447826 292213519536427738 141945192469571642) (.w4 416234293726092218 182610599936075510 54398486019642442 54818928992388614)))) (.seq (.seq (.seq (.w4 125750610196236938 90290342621286318 182196260105291258 416271488439100390) (.w4 351219728883066009 76211632883697634 72556787518874666 76774604317463498)) (.seq (.w4 54398391569550142 53692994716632582 102107420867504674 280531612218371346) (.w4 211129863577518 248334890971235178 110272003409382042 183453925370563642))) (.seq (.seq (.w4 310681701454253410 216676163346311366 283660674854617790 141936911732247382) (.w4 416235466467771854 135190776517169070 196543740052576918 117877514298137178)) (.seq (.w4 95632860723221562 90284754540497846 54961045121992186 169801912505402902) (.seq (.w4 73541935862230290 169812168647972566 81349128001239 175434628644668602) (.w4 137290053527569595 123504445615704510 25967366005785426 389080664306156222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 112944753005110246 111264286866214318 122092930190743254 96064041102805854) (.w4 349526902038006306 54397867583542138 405957648439117318 384293292002814771)) (.seq (.w4 136870478341541726 141513784435345854 212732013050667574 139685726406641126) (.w4 323356253282443642 71988919763539002 70864381306144250 54679411232540186))) (.seq (.seq (.w4 373176164284827150 121107574493613330 111264286866213534 103515504434940586) (.w4 175299216972778894 54255961860148062 349523685108427298 169812168586892154)) (.seq (.w4 48070143934376755 210473830810976938 24700221639033318 126042337325942258) (.w4 100982770891434802 323348144380119934 92678726414570554 122092895851711414)))) (.seq (.seq (.seq (.w4 95493978752624334 97181368487316138 175299217000565282 54255961854903890) (.w4 241974230513166882 73823519562337598 102956072169834538 101262261451819610)) (.seq (.w4 123217326815644234 122092895900341110 370186653415582994 374722764845551030) (.w4 323348238886834158 54255961869456442 405960216561126770 269301911253521114))) (.seq (.seq (.w4 634059599577626 34692840999420066 351497385630829838 320958815356262426) (.w4 302515504196296602 175299217000571878 211604167744490894 320916931784543510)) (.seq (.w4 45924289105043350 22870552707138954 71146444787752422 152634455564952466) (.seq (.w4 154041873399615742 154886349870403874 155730744736420142 156575152487338270) (.w4 180078295863857422 157982484422660346 159108362855583970 160093503800157066)))))) (.seq (.seq (.seq (.seq (.w4 161078631859949746 162204501702938774 163048900864184450 164034054693658730) (.w4 147005325404213342 18934223966896558 32299994474418250 148412137499857498)) (.seq (.w4 34415253122252810 180501341541830862 303366281291179782 284651365007037262) (.w4 182753201516780886 54960151888466318 118574119579092502 146442276544384394))) (.seq (.seq (.w4 175439945899911666 323349729203916146 181630087939068634 370070391929505050) (.w4 166285811563829010 300972206560449150 30893152194729854 156148245486305938)) (.seq (.w4 139686275807903942 182188276012224870 122095120855797106 11896039518578382) (.w4 244078773078266586 211608995211057206 30470712098358702 320961430709272850)))) (.seq (.seq (.seq (.w4 16959690130134290 117868009562771814 122095120855797106 150840585186256590) (.w4 1346792451276833 377774645151859598 30893285304113022 70512631283974)) (.seq (.w4 27514932751433766 150812135276482050 352762283510664510 371902010801990046) (.w4 224830390468548710 64952345997150250 236942507479346618 93245266952919042))) (.seq (.seq (.w4 53837649240859622 92678726414566902 54961045170227798 351072789405828630) (.w4 95493978936774030 121107394106559146 389070442318858910 349808381309430046)) (.seq (.w4 69877900609393526 406110411640613410 16684322424270267 70487154560310) (.seq (.w4 100988977038164166 355013993186928918 121107437060032610 11902984431012386) (.w4 352768382419668478 102389454257064310 111264282571378094 298812938))))))))
def a20 : List (Nat × Nat) := [(496,623984347577682881128712880157),(2798,153542914242570018222735553),(339,2430969083610022889148509575475371687106813969),(2450,314466996702938072267924676625),(1539,23204159864966949933435685383623978854805714894894),(404,4198963915552038826434058030137373),(1461,675196651753540463611533142978024785395883),(302,16120866316192651868477984251707318901613588478500113265958929),(2631,42373341218140608258581917587462144029),(2764,2372493185738110115347963193855416711100433568553255551005),(63,3137560994151202754955575645501270728444686733902726562216718719839161854830212995652305958305802),(2021,3033097370913735246561238060058167822321287178),(9,10425500239767656347889562592329740),(2926,328066598711435308900907578767958641721373),(2279,1013499894526602104419914730622482813032245329825441485496765323612842409016410141)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 350799771403748869 320858678074484438 915302640064101 81279818807316330) (.w4 74017649658142 64952345889543970 216809723684785406 101263361082985270)) (.seq (.w4 53692994731575894 374857893300080014 91271226962283610 54255961854905714) (.w4 175440860693604138 175299216977241842 175855058785078110 391718454266761946))) (.seq (.seq (.w4 279048094717386490 374578020216937921 13722847902897494 16685907142836334) (.w4 175439945899904726 323348749651217918 77905322058683450 355154786505658070)) (.seq (.w4 123500653171379450 75508263450126122 96064049693789274 175439946131122994) (.w4 175299217250264818 54397957744692654 11894055433733638 323349939715116542)))) (.seq (.seq (.seq (.w4 6941113131281686 80198075482514 333628740991652582 126042298853035954) (.w4 95636683473759674 121108369024157194 349532854899248526 350793539433206650)) (.seq (.w4 411915025488348754 118994059864509897 301256661209427218 389220779049025538) (.w4 120547265950190894 101262927291295594 121106264490314314 42302281915763234))) (.seq (.seq (.w4 379501238281372430 349805958949049210 405961045500171126 124201347044387059) (.w4 41729994632664994 208361853768894750 117025203755745318 100985764402628650)) (.seq (.w4 93100938859582522 123227252484933130 116886222957776270 124167632680725782) (.seq (.w4 405960916571461206 264375803800229463 346259192908555162 41729994911978518) (.w4 42295354318454786 64925735722877710 122658860874929126 374865065676968838)))))) (.seq (.seq (.seq (.seq (.w4 125610809304623346 301541985510556134 389081355828528306 75511222638946590) (.w4 351072789405830234 95495739851345294 97181368487316138 175299217000565282)) (.seq (.w4 54255961854903890 8912949796743714 30893285454064114 227502293813494022) (.w4 119275822518837654 135889249837711362 400191169165993770 73820435638847530))) (.seq (.seq (.w4 236942507479338234 198513072944912386 93100676877324042 54818928992390070) (.w4 349525278309944750 96056250047468410 349806723211536114 54255961854907254)) (.seq (.w4 351075224663042594 405962467050071014 227083984519802134 135507405858079222) (.w4 323353019122393477 169800791176580374 382174644835229551 182191540239800338)))) (.seq (.seq (.seq (.w4 179236313759460626 132650449413019894 283097089238044426 352762021748085906) (.w4 388789912529077702 122523418994609918 117738211331608310 91271192861149850)) (.seq (.w4 349813693971237578 175439984536266490 182194546416358262 95634518592653410) (.w4 54255961852545854 53835158117090858 54818928965125622 406100155215325730))) (.seq (.seq (.w4 306844604583193874 277745457053369650 304627352275714922 27514546216177210) (.w4 141241496438640582 104786265003200462 102961690133207278 141936611085331030)) (.seq (.w4 105486142749484006 54961045122516490 54537445420893718 53834844687112794) (.seq (.w4 101827298875213302 15106314112406234 170509602516439754 211121294869378) (.w4 272258202426607022 35818818222101954 27517806374490906 46515295935894234))))))) (.seq (.seq (.seq (.seq (.seq (.w4 121394237748609994 133350177199434214 346295059096731650 42295371331999170) (.w4 356283714304541454 399485961509605326 237357534417587290 292243033149999622)) (.seq (.w4 118855916438619914 182195736199507058 396397811206398950 54397987854159230) (.w4 69877857662600710 63449811867478562 217095910452831761 142366846581673926))) (.seq (.seq (.w4 46803364759667890 33848570728619946 70383777153046 30048383652791146) (.w4 17100358626123854 111254919559184726 94929108836616990 237357349722326546)) (.seq (.w4 122091409728408070 139834911829592910 120692264121739322 117871355571021526) (.w4 353886070230026938 169811361145095722 408175836937137430 63406007387756818)))) (.seq (.seq (.seq (.w4 54961045175610482 54537445420893718 53834844738487850 117871355571013110) (.w4 379500293110696634 349806710571207502 182186811464683398 400368152254948326)) (.seq (.w4 34692484560395617 128145818953777174 374438863080325994 117168290712071310) (.w4 141231665156132610 406103204828484666 342912033882150315 35822941493732326))) (.seq (.seq (.w4 220575973300179674 119557129993128318 169812168617957978 285065305459693695) (.w4 298865030875644794 30615546940686354 195139260190098262 348547997171385806)) (.seq (.w4 24703773677522786 76076736457670998 103796111849238066 400331911321815198) (.seq (.w4 122092878669483910 323355179517421626 76774118986681622 79025755472071606) (.w4 69877835909367774 237355468529405186 53692994716636218 79071673074919970)))))) (.seq (.seq (.seq (.seq (.w4 373735978797957989 302658578076995382 142359622364114334 141946356424442198) (.w4 405962467340129338 374433872685998491 182190251520240166 405962467112191586)) (.seq (.w4 260153249400269351 379639879518199282 84937000585071918 142075317262815110) (.w4 123500644414196986 381340824099300322 142368530190371002 75515530296102850))) (.seq (.seq (.w4 54397085899490974 54960151785833990 53974478256014870 178530943645322498) (.w4 182047654353376214 53834844687111058 406101650102617590 170329709029960978)) (.seq (.w4 31040632741106354 211190235472290 290975674178273282 118862676626440930) (.seq (.w4 291015123440697686 29352234010746005 137008716150415202 128153098907757834) (.w4 121248805877518278 304346744922900310 139825286775117358 12033577142788174))))) (.seq (.seq (.seq (.w4 323355089202384814 84096226477411606 54255961828297818 61011374142982942) (.w4 54679411231753730 237355528714520078 121673011234671986 90288658779280438)) (.seq (.w4 70872906816226810 169801912203675846 85229087332740370 54397085874199206) (.w4 240075359948703238 313780657819033997 121250755920602730 199778048022742230))) (.seq (.seq (.w4 290985312186990594 240032096400900582 53977171192120498 323348006662245786) (.w4 123217326815644762 55522693759436738 178246994789735002 176279259818562518)) (.seq (.w4 53834844687108294 406103204880778742 46514664459185426 40181946883573030) (.seq (.w4 133349828947280370 67910174143745594 362897985422567058 350932099129219694) (.w4 76777877082935246 326864010 0 0))))))))
def a21 : List (Nat × Nat) := [(1982,699662752907771874032564093213370311106577),(2765,4772680732274541566052375447374236424025268240),(2278,5731465761697959428480406047422519797673746462),(2460,190081260189335813029470097417269033693353967710756894),(962,4772680732274541566061442391021346142835556369),(394,512555236378760958626408677405),(1392,1557178614939380998031269458373570306491825789907807625245),(1567,10953127645294376731006506835058743),(561,4422077862433411786365916691021853),(503,4198963915551817280847141352488989),(2493,4572858604732781086228850359688436214131494672675608526263444876555641137493661499744077259997214)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 139825660409489141 323349939409857866 301778115131934194 272966133513529730) (.w4 634523483053994 30189125407670278 53550981840044886 169800580826989246)) (.seq (.w4 21185219355847958 71848173645663802 240735543424654094 57492065041325050) (.w4 139823061950595774 282965169432629186 70865451081992350 178249477334568322))) (.seq (.seq (.w4 237356185899570230 84096209237255142 90285295706244618 106893178325108218) (.w4 54679411232540186 117166091860510222 54583350101083690 54537509843969897)) (.seq (.w4 54397867550377514 379546210908833286 49048292709833225 3870403336404998) (.w4 284822674315355110 71287448483072481 38918251517782354 3448075170548986)))) (.seq (.seq (.seq (.w4 16677472045436622 120550349845375246 100985764389785002 89723239142198198) (.w4 57779677602711650 120123283875628046 114493092931373238 122094111236098458)) (.seq (.w4 141936860205877274 405962467208668134 105204710753340223 270535840060348434) (.w4 3878971796161862 20900077532782495 68053995304846086 4866801508620638))) (.seq (.seq (.w4 7248000013893878 20344824188174342 71844332903202 345726942443671494) (.w4 180642092033972206 16681827048035338 120550349845375246 54396939873225638)) (.seq (.w4 176982779755694910 122092578004084434 182610488289334218 125749308804236906) (.seq (.w4 114493092931373238 323348719584219074 101308196235056186 109849056700992629) (.w4 182753201674454538 31039752505040799 219363352838410 117867764612923394)))))) (.seq (.seq (.seq (.seq (.w4 108441452827742938 133355348162448390 142075991493509594 349665491765759330) (.w4 122092578004077374 182610544275952586 125749308902671978 114493092931373238)) (.seq (.w4 323348723936333762 284822674315220026 397523934437641357 182753068291132234) (.w4 380601485471845234 287885754752239854 84094001619470022 348115837502163446))) (.seq (.seq (.w4 240311115015333566 62841868050176638 86491877590894610 142358943832280246) (.w4 379500400604419142 343614909367127382 182194546480451530 240986456534625554)) (.seq (.w4 400047077514084354 399101514529580006 344322101608648737 116751614291673538) (.seq (.w4 187927568946234806 48769720908191322 263821606919671842 38774451545249110) (.w4 142216346530677126 323348711087997266 192224618007571730 256818989111254145))))) (.seq (.seq (.seq (.w4 121390419589535061 236090334428073386 105489913885825042 57775043298134614) (.w4 120544238036388022 125749308773832746 405962467208668134 79315489944147287)) (.seq (.w4 74945266175380794 90144661324761598 104641537473971714 86063553330220374) (.w4 136975323941645590 224550229858659750 53835999933836326 92959943653000706))) (.seq (.seq (.w4 117877514386872106 78462264355918906 101685642165818314 169802406131731310) (.w4 136979129282669846 190207499699165674 74946279818599246 405969678408423954)) (.seq (.w4 394850823228855002 75366576512633778 34695701510693798 142080861896777034) (.seq (.w4 78886439645416658 55663542865823690 217654204559984138 70486864364622) (.w4 120120561025490050 91974175628658870 349666621389212490 84514779630343114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122101949658237326 182189018857537874 192224613712602086 128143658611841393) (.w4 280141649593699234 282112730123673114 172052706943379002 123075717688268286)) (.seq (.w4 233420024411131702 84093868588992594 36524975333640694 141936151562486098) (.w4 323348719608729010 406103204905421154 128143560102287891 142086526877896546))) (.seq (.seq (.w4 38916477723938002 244539630207307106 208507887022708286 47085299437475410) (.w4 50603384388391706 18648337859019714 123360740071771518 349665972885718454)) (.seq (.w4 139825321112048710 86101340680557626 333064777502885977 333095632821097530) (.w4 137010081736624341 333058833392272090 78885808287186946 133355936420267978)))) (.seq (.seq (.seq (.w4 62841867857494490 176981074912939910 72975490921998034 11893432476044686) (.w4 78466722792279542 323348719608729538 177017758235038778 27526357366549017)) (.seq (.w4 352343202092751186 348960262460214322 182615582122251174 343610941097710666) (.w4 182194546480451530 348087685392962266 419047523087101418 139827039098964690))) (.seq (.seq (.w4 319266653817864958 284786617702483426 182753201459236222 343614909647488618) (.w4 182194546480451530 112663113841480410 101686166253415010 413604682901558218)) (.seq (.w4 142076094622799637 255235043794554282 112523889069337154 53844057583322830) (.seq (.w4 105204951235496450 247349337780718534 285917551356741518 121529215745722778) (.w4 121108948848022598 348401104975103742 141936559568530922 182753188628734950)))))) (.seq (.seq (.seq (.seq (.w4 343719626343518938 277464751079097718 263391826834039666 114494257085219298) (.w4 103102831306149250 36526955353018318 142225718277898578 121109988345979878)) (.seq (.w4 169802745729059378 112663113682890002 102952812238547554 176279264166218570) (.w4 395552311645678866 239609755138984410 25695962607061222 311383335861816242))) (.seq (.seq (.w4 116884779809441282 84523026008840534 57776336306112694 182753188789031894) (.w4 303612873841119962 226943509988442878 51446512118604658 121107411254578358)) (.seq (.w4 343614909559280530 142216346880511254 182194546480447826 18507827166286554) (.seq (.w4 27944232254505626 241012950969549482 169800546463842510 207525489531792662) (.w4 323351734880643350 271452612566778194 174305456299247445 290274349251635526))))) (.seq (.seq (.seq (.w4 271413846300893030 182610557224425602 120547098469534966 57775421267712690) (.w4 89442129249766178 54396905483863546 76914706043570310 101545179602038530)) (.seq (.w4 122092144476490242 72412541005269898 91977508776513282 101582464476588578) (.w4 101555049484588561 53833757955524470 77770383796668554 11894080959876478))) (.seq (.seq (.w4 97472292132818422 284786433135675842 323348719584218442 69635054619923514) (.w4 246373405165424557 121531152718431150 97462920563852906 182194546489232266)) (.seq (.w4 139799943543591642 349665973095172026 178246836142550506 11896658183918662) (.seq (.w4 135182702021512694 169805339837013918 247358566558444818 99722631688169098) (.w4 247383654521701882 0 0 0))))))))
def a22 : List (Nat × Nat) := [(280,53337849476694088765415074259907354640),(2696,62567777851222579554271261),(745,348489191548211867647864852089787508703344),(348,82514315946559164798951453),(1824,85405718298590305237754714952154087471),(2366,39216424839580847745546625149389856797),(2938,631422266597884367014723141832),(2268,72846451587898182804783291),(2023,41874880831140402035111698424697962525),(1712,1164792403540099007037168956363472862298911233417790332938),(2894,23295358716172788155518222806630141009877566603296),(494,343043676127646068626886926014480593960989),(1757,224221640945118508801654674729968312758468322671561658148317413408)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 413277999165278337 182194546489234506 421415837911297298 112954756142663842) (.w4 54397382262459442 97466287871174334 116507844901145482 407368227087264417)) (.seq (.w4 121107411254583954 121530474087910638 72411200951618838 52991789763726218) (.w4 11896662510342062 182194546495786486 246329344311242002 139833898235396602))) (.seq (.seq (.w4 413279944604454126 142226813494953914 284786433120207186 405962467208668134) (.w4 255934852971136955 379087022716950130 101123233479857042 123357523196185098)) (.seq (.w4 91975674690340278 142216672967986506 109745238592791526 270149305039268593) (.w4 142081699414611422 101694111902406342 319412373576289590 76634777415782318)))) (.seq (.seq (.seq (.w4 25130169431164418 36523141421010302 142216801908490578 323348504909122958) (.w4 279481856492901434 54117195738843249 87056262065363802 103802425449851074)) (.seq (.w4 125749308824030590 142216801919502346 405962467208668134 97181939452911367) (.w4 67212744449656574 100278697035246346 76915788363138578 86348743738591362))) (.seq (.seq (.w4 72411201013093446 206298362462407546 221879245476800733 71716421220632282) (.w4 100423913915487130 21185327894564410 138566711143236174 72131220615536014)) (.seq (.w4 54115868594080694 182617540836656650 182758956673074794 133352895605181306) (.seq (.w4 169812168645219386 311385260242143235 121107411254585006 213992255202071442) (.w4 206255099208870874 57778316094671010 182194546489231370 25123211596868130)))))) (.seq (.seq (.seq (.seq (.w4 282079406542630162 33848618093059534 77900183180786 141934768775831038) (.w4 121527587890468582 123360246107800590 182194546495784374 379507328281288454)) (.seq (.w4 238732260349252314 195004715883768386 54115426212326474 133351349663508350) (.w4 319413717879689134 62841945120119642 279440577534306498 72411561735030198))) (.seq (.seq (.w4 125749309035450114 57778316154965374 182194546495793698 422819291489709330) (.w4 93522460136516762 405960444195050554 44122398993592051 171916092986563990)) (.seq (.w4 287319917536187098 89019057798844214 89588673631818922 36526951005095790) (.w4 401878537346813898 141232459766368150 323355960929492894 303547967001662522)))) (.seq (.seq (.seq (.w4 108299303389697341 89721817471977122 142077979943569914 211880892385930402) (.w4 9499804086633862 234120993256046870 25125217265719786 78332676681303514)) (.seq (.w4 405962467340128174 287182259185233174 9506976795529014 401885160146012254) (.w4 176567074069352142 7249430515885778 401743417697176946 72454023743898))) (.seq (.seq (.w4 182618305321308078 56368939680597610 72976113762372914 141935365568006710) (.w4 284785960580099826 323348719670602274 405969678447219770 9641860170425715)) (.seq (.w4 145319550777104126 349670422451789398 133352363015471582 401747425145195874) (.seq (.w4 12037365327006106 52716482388230474 119698000891678658 57776301815303446) (.w4 182194546495783950 178247003532101186 379501444179234190 422893357126978430))))))) (.seq (.seq (.seq (.seq (.seq (.w4 68331596197342921 425812929757906450 87330946856855466 103525327044806394) (.w4 121532260838869558 284784027875216630 323348723946564130 422886150391796794)) (.seq (.w4 303507465542378781 102680189129528170 54115207167936370 348969226310059530) (.w4 120121166615876678 412717016125606066 142226813627598742 406110411652146150))) (.seq (.seq (.w4 47366420928107226 121112974410456686 25131625322974054 68340645720297418) (.w4 379502982103375774 406103204697023462 183743393278888807 106756937988122406)) (.seq (.w4 53834135950134410 348125037322372610 182753188634633918 409198427794279122) (.w4 75648669893986674 54681966853554178 121116529735966318 142075008067507090)))) (.seq (.seq (.seq (.w4 128153747808784078 409339316451606858 68330440826367442 57778316154965334) (.w4 379507328268963786 422851343899889614 406110411640606026 331085635125423571)) (.seq (.w4 54406466108067386 182190251721041030 329014245371483210 176276507024238253) (.w4 29629572897514630 25977480796511226 141230437029578210 182751225687911890))) (.seq (.seq (.w4 36532959661329654 118861499891519434 422851343899889614 410579034348131034) (.w4 57774824249436618 136984248883676738 15561725250447882 34699017444469314)) (.seq (.w4 142076356425360518 331086592935005754 247497965350365586 182609745220021866) (.seq (.w4 72695257148757066 53835299839215354 12034775519012046 182188988725011654) (.w4 418108282522903526 21888749233049397 22487996020884094 397946907098950697)))))) (.seq (.seq (.seq (.seq (.w4 138556742452447114 17110726935380718 331227296288804802 59332338363334998) (.w4 62841953886602746 422858378885400594 116745455427586770 182194546495784554)) (.seq (.w4 379507328268963074 400024031958995674 121104830208607650 51443316833856358) (.w4 206084306746802890 293226632404207794 170089284250305026 376824992291164846))) (.seq (.seq (.w4 14296428207613462 47218267297350838 36524941204718282 406099592574733570) (.w4 333031557057817874 141236969502479326 141935425678412122 178246836159719338)) (.seq (.w4 56368939816264678 169812168592394258 333062338096965143 72694510155270322) (.seq (.w4 311664810883352666 405962845054633538 281794766175022358 36946444978688838) (.w4 344747853079445506 331228211066635006 343050756881318230 51451026129225466))))) (.seq (.seq (.seq (.w4 117871355595656626 323348719914255978 169808470676149306 240990670117481750) (.w4 327144294081430854 25123250245411814 352865677596103386 128148310377173982)) (.seq (.w4 120121531566981450 97462473940341830 401458017121801162 327569311204315014) (.w4 113226575797880386 103937317715642882 423411080967554934 135180726307196878))) (.seq (.seq (.w4 405962467208668134 421584607811776259 85783044753534722 317997997847808090) (.w4 91981477383318674 97470707319245250 142218829131354062 135180726307194434)) (.seq (.w4 169812168703550438 120682398589953119 117728831273643114 86344788073317890) (.seq (.w4 57776301755013790 47218194062312462 103796704536891338 169805339837009666) (.w4 256923983005461778 70813295648266 122101490098055278 11719915408630))))))))
def a23 : List (Nat × Nat) := [(512,1078502368329102213168005633322184647609122955853802618696125403955232),(2023,5111679788957568607801720998969373),(2769,12698222892164886017846011194205641027692064407581),(1947,10425737934230128582460572311183407),(159,10953006325961121351297019234689049),(2197,2819569409460403685111329209049117),(3004,5111679788957568396122091071717405),(374,17356882016618854439738976836760567208646172459037),(2327,343039023768702173775416231101245583245341),(2728,56997907260730098854386991519806827984413023704572312876304943609655819739152)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 182194546720968649 344431538427735318 80885245477070 12041093624824554) (.w4 47229146541002670 56368939700388554 51443316658604190 169805339837009866)) (.seq (.w4 317965512083057942 139833747865013126 135180726544830410 323353070415195890) (.w4 405968866710459450 416378474887877338 182050669340462234 90285970068801026))) (.seq (.seq (.w4 381753518852999994 91975056145452050 182190118365759514 245484683377839534) (.w4 200203146867580806 68050224271396410 120126384913981430 42160229063037658)) (.seq (.w4 389922065815503254 253264431196209522 13865363537333966 15833923099099318) (.w4 70375187087370 4011149418500038 331936008502444142 17243076163996674)))) (.seq (.seq (.seq (.w4 356140545808073646 85229148591688090 323348217160341822 57775713335978294) (.w4 169805356885413246 111122367382400274 122515177019214770 133349412443301075)) (.seq (.w4 105345452713647022 257306756953739994 347132715256061286 99715398968616850) (.w4 23014915220637186 493511097521434 4011149414694918 331651570151522414))) (.seq (.seq (.w4 117870762592373914 182758956696405610 182188516360782306 141909451090760410) (.w4 246964289870699370 123076585145837665 289709359267781214 138556514809481662)) (.seq (.w4 209495523398979130 207385036472784138 217659379855331362 173177915536381490) (.seq (.w4 41869533795262378 40753602503181334 352820840694650 70375187087378) (.w4 30189121141146462 123219233840235350 103093326333152562 356420075238395034)))))) (.seq (.seq (.seq (.seq (.w4 97464028572484286 16966402980120170 284782670920880046 323349939684969974) (.w4 30235764835685082 112803706159835017 23011243050864438 133349691515016474)) (.seq (.w4 103093674443344046 25966820598287190 108729839566389730 323348088317739346) (.w4 284793889120130106 331969732914252498 374057452827519365 410429165491781974))) (.seq (.seq (.w4 113509094421891250 117165679575896002 182753188765705434 405965976142031394) (.w4 339821258406204122 75227239152692170 113787902211206818 87340082040080730)) (.seq (.w4 139824913110740314 182753188765699454 408530926579559702 412865862493999041) (.seq (.w4 135191227536051702 57775713404396518 100252717685738878 77769220120840706) (.w4 420360082245889706 420316840464292713 125752264087375790 408500689757613778))))) (.seq (.seq (.seq (.w4 117877514298133202 284793889120130106 121112865111118554 379116791243942422) (.w4 128141657126014917 133354278588975402 217661810783621154 3880148734253374)) (.seq (.w4 82442165793521838 105354029550341201 226660918469006242 299427791908310370) (.w4 122515125454965962 85220215048574010 17252253453495570 142360301235405742))) (.seq (.seq (.w4 141206798516167654 43570165048479062 91983517134685014 125749308902804878) (.w4 120159812731085798 141943242457684825 299459373027233270 348395654735277161)) (.seq (.w4 333621929306817366 120132045729375818 125749309049082954 169805339837009870) (.seq (.w4 91981692164803927 328416695206063783 26954856134681446 114636831743257878) (.w4 21329131994287822 405961595255721370 53834646101136090 356108734243740942))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142077709384484354 252416913780447982 120542429834317622 30054096113704162) (.w4 52293999230255214 412857732115136994 72693504806825638 142365107126210438)) (.seq (.w4 182194546480447826 413108851689722586 76502758537892754 239748946455104714) (.w4 178247145073218618 205129224080960786 105353286677368674 169802895825373314))) (.seq (.seq (.w4 117734336425602322 208925546749176390 328556101119974534 121535636959863934) (.w4 38773296164572406 328599244418777090 142077748033562981 105624157223192082)) (.seq (.w4 85504043700128686 122517560798420190 182191922233411746 237401351989564122) (.seq (.w4 142076631472213813 237357135029930066 109011211660234082 94649347772976554) (.w4 369507927162030602 52284881249308366 115197944242963134 91983517134685014))))) (.seq (.seq (.seq (.w4 57776336118156686 72413275323174862 299423131864468346 182194546716781914) (.w4 405962467304213334 121112865083731222 92793398874680426 221879266887273602)) (.seq (.w4 306740923029327202 62982992038404810 121532200754154034 72411201013093434) (.w4 313399591100812154 138558666773434165 109853733961148710 54397382257609402))) (.seq (.seq (.w4 273113304889894590 33858930284237846 182610488289329730 125749308884977258) (.w4 77760617081276426 371198241814810370 52284730715214922 323348724240289710)) (.seq (.w4 378983260760118330 110130299524556669 120547467926250706 191198219794582902) (.seq (.w4 348399365708516602 121107411254577866 29632931504919442 378935689552790358) (.w4 141230870598976974 77760578668146134 57778316094671738 72413275323174862)))))) (.seq (.seq (.seq (.seq (.w4 284794774108442370 405968866709939174 233702992950170330 216533441522896122) (.w4 38774451540274562 76631564607357038 121530547302247530 11896078180099046)) (.seq (.w4 405962467417195438 6123629098080927 145316965302213486 21604563852009434) (.w4 128145711675147018 385000325367794982 70722926591674490 85223866007225858))) (.seq (.seq (.w4 141233701083613590 310828490690470998 182751337429929922 125749308902803050) (.w4 408499697620158474 379504197486452638 239292070681449178 405960092016905094)) (.seq (.w4 423561087166745143 76634296373160638 355715653289838554 118997615971608070) (.seq (.w4 319411248467480494 62841945120121474 103375952588900718 11901455434844170) (.w4 182753201462644214 142364660691175018 405962845297257818 62993019505971930))))) (.seq (.seq (.seq (.w4 405959512271171070 120690559008681471 182050467658274454 54402029392956770) (.w4 185141817416681114 141232154844147074 141943242481019274 38774451540274686)) (.seq (.w4 400046312825488238 178247754954115918 123217434309365118 27517831895649538) (.w4 169805339837009870 333166260337061142 318852988448871226 248194895707341582))) (.seq (.seq (.w4 105353437014593082 102107901977233050 273913454162154202 118715784677234458) (.w4 54116607595456138 3026352105524054 203022642632392718 263538637370756814)) (.seq (.w4 71285750826062 12033809069843302 93522460135853998 116747323718962586) (.seq (.w4 27515899216987754 178249589138329550 379507328596905462 333163674766742234) (.w4 10169544151866 0 0 0))))))))
def a24 : List (Nat × Nat) := [(2023,623984349237984423354747306013),(772,42374274397173443822739983147140759691),(2356,5192893617573557312009704888991886),(2657,28913528443060595545810796914642493456),(806,344181486654700946410321453072),(2986,631425893486019147552600973358),(2902,631411989473696705004142051357),(2773,500937851964771034159683582280359788011537),(2985,76473450479728548881326219),(2333,10425502721994853726056594022989871),(1793,33899370839958063935727914137530130586),(2842,1272644375243552960574397046813),(653,626468691908126122622890229899),(893,512568837347660967013674893341),(2943,5152328797761754100300256120021131),(1266,23204159856795520768389259247639110135820098854941),(2265,10425502721994853726056594090090525),(664,40047192336936140975789441949834133533),(2367,1272644375243557444931295764484)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 27522522257763433 203022642628042331 169803488604136422 114914682750277259) (.w4 349099853324423110 401881745720810526 203442234918768186 38774451540271086)) (.seq (.w4 120547261815783426 100700930751666542 409899586305197934 113509094421891250) (.w4 93524392776107186 182753201515473206 142364660452492906 117169519192124762))) (.seq (.seq (.w4 169811361197131330 138526313941642518 207243654751261922 260154018282802998) (.w4 345862379808691714 310819110277546470 373037570001932226 56089861433005150)) (.seq (.w4 54124213706360330 182049321004510914 53834385040025018 72693504806822554) (.w4 182610518406926214 142364660452496458 56370924222623066 406103204880780790)))) (.seq (.seq (.seq (.w4 91843148054506770 138533786976333562 329968698802373210 56367127225763970) (.w4 169805339661764766 407092841299422482 21885313066274658 54115864465837878)) (.seq (.w4 240739164094924930 12033856288785238 399636306761023490 117165722253593422) (.w4 141936125748250178 135182010829054594 405962467340129338 62992909117861627))) (.seq (.seq (.w4 182197553004612146 139800385600951370 77629599301054202 125750666094644994) (.w4 323353070743130062 405962467392427066 348256836985069471 57776301732079682)) (.seq (.w4 91555296316560246 122935593354243350 242983537961271838 38915326436115522) (.seq (.w4 308994457982796774 181067014369116182 14852239793657734 49047575387777294) (.w4 323348088334126910 171916092665171222 119697953479918586 169800512244613326)))))) (.seq (.seq (.seq (.seq (.w4 323344905859275527 122935593030357722 308989870971486750 14426763161305334) (.w4 38915326436115206 243410788409213926 273241840085045054 234545490655646746)) (.seq (.w4 217661810878910498 54678818808073642 120544551525221898 35817912313390722) (.w4 270573072073429782 117871355224196342 175290305000838214 119700028028687226))) (.seq (.seq (.w4 143342628709403474 97462937723021378 169809647501775930 233942255122722066) (.w4 71642440343914 143341898583180302 122095331284550054 97462937723021378)) (.seq (.w4 44731726136283866 273241840125023893 234579390729624074 18373966746949821) (.seq (.w4 23573969555463195 207943330601835546 38915429541943678 211125565719526) (.w4 168819812284833478 124770941146698426 118994025363610726 120544551799817738))))) (.seq (.seq (.seq (.w4 7249430537905794 270573072073429782 277604697933152938 126315741976134346) (.w4 117877514298131702 175290305042388038 119700027892114562 103523488763547022)) (.seq (.w4 379507328307234842 44731730431120090 124775661407247761 116742478904623626) (.w4 124799798986738994 70650248894789 67067260915748314 356561319523321354))) (.seq (.seq (.w4 25132226730592358 117728831219238418 389635509758135806 11892595147220666) (.w4 323345743258517834 116747323775847702 328838495382210154 101968036282831930)) (.seq (.w4 97462937723021378 169802419311550366 23538700714192146 106472146951406090) (.seq (.w4 112949640612613950 217652185857198178 201617037051366022 170507162968589638) (.w4 32018510925733386 123500799010214982 143201891221046286 405962845297247698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105767672453894874 190878644996614038 23995743920660398 323348753954570954) (.w4 24036108184390934 18368619712155457 200347311557775066 201052167373269086)) (.seq (.w4 171911935282979238 13863473837970202 35403735404708722 138979246874887034) (.w4 106467912088485898 143622724981948534 343611104002512938 122093368484496042))) (.seq (.seq (.w4 360924967641360450 117729213477227810 182194713919292978 112101156887792886) (.w4 346850432762842250 72975499520576542 182752982659566122 123502719017096054)) (.seq (.w4 97463869715054922 86523553222569238 109180961627246077 11614173547530649) (.w4 362613766017065958 284785282019822462 125573379771673122 125653260427788626)))) (.seq (.seq (.seq (.w4 323348753969909681 343612212186483099 125609572110895514 72975546998391114) (.w4 284793889236001766 103559995981368626 344004240659257377 37655526868583462)) (.seq (.w4 169809647501247426 345726951065289775 71311535053306 321379576008475694) (.w4 36522145169871546 117877514198781930 50744228120597210 126315741965524690))) (.seq (.seq (.w4 169812173129979662 118157941306595087 77900796380487703 255371460654081766) (.w4 371347478863743254 214561583248115598 143343771196130786 182190251697180030)) (.seq (.w4 143247967721818834 128571879834065349 33855623052984502 211121328295178) (.seq (.w4 4299041294712834 217654848629702770 343611589300389362 289010769663561702) (.w4 106330468896938018 93099895187770154 54396682158279158 62983073411042082)))))) (.seq (.seq (.seq (.seq (.w4 103523063790112114 182753188765698770 175434628970120810 97501077046894494) (.w4 54679462983444237 346850432800589322 351813718557529158 405959512197376065)) (.seq (.w4 345726951056903023 71311535053306 321379576008475694 117877514474951354) (.w4 169800142648837134 6404897910465171 137571571706698562 81842777494325618))) (.seq (.seq (.w4 133916047561393850 117493007347164134 15832969898043869 117449679619824706) (.w4 133914904903880074 141799167836756606 123498745956470774 89723367966974610)) (.seq (.w4 99856982572729866 102960066620762094 351777048022158026 343614956633918042) (.seq (.w4 121529795593702922 227366989562848230 182194714030442090 118864390560614954) (.w4 40574520989920534 328701077779059978 357029923849354 16122763916017686))))) (.seq (.seq (.seq (.w4 181059240492990930 256222426718868494 121527184321616210 9219145264073974) (.w4 273382573316572238 41776242955718066 309282130634938209 41732520316961482)) (.seq (.w4 273382573308838990 169803544540679550 192741444438632919 27524046675586154) (.w4 169940906122970443 322082176924588870 12877899254405954 121949542657884162))) (.seq (.seq (.w4 78467298100973274 37516700509474802 123498741660059070 118713731530828246) (.w4 359657698884259222 102960066603198966 351777048022158026 121530560059083354)) (.seq (.w4 57778316094677990 91555296316560250 169812168912077582 343470366694083511) (.seq (.w4 323348234363011410 293238055807193818 390206259254596482 122091066094198362) (.w4 25123082920986038 27517398169093134 227406464709234098 0))))))))
def a25 : List (Nat × Nat) := [(1942,85408050805406193591830557551380258845),(1442,58488628277433167098254246660297457693),(2023,62569438152764805588697117),(105,39879760884716422744619697474464120849),(797,2854842514969381785490814896845979478098526334),(775,5111761491791789025625038236401680),(892,7379562399783622811677),(614,76171181973702505839591521),(1544,1143933674213022363075170386059),(267,384640742655736241246164756811211505749334895681298462),(2053,4616601380501771607774910129472247305859219485),(1017,113996642980427649731276223737415537367634149774000184084706814644820260954142),(2499,5111763974927046111320416214810764),(731,72846451601408981753651339),(2212,188589067140276421203920648954235335357088373456216081),(296,11852602596260145709007524835826672037879378430880921625534481),(897,343044506753018008123775255914423362379805),(1615,103677183248507297125186993637727761719595438107395499228043395101)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 91551499428895037 169803407154028446 103092428701735231 97182377829935086) (.w4 121529666938275582 182194713920873446 105530325400619562 140389469622833037)) (.seq (.w4 343614955595473894 126497685480738314 140108028753553345 182194713976834998) (.seq (.w4 358154116998433322 78468079703363265 181203779139868006 212027414994944730) (.w4 228636581947049270 31315124145823242 116751614285251010 7717766331696566)))) (.seq (.seq (.w4 118994055569542849 25690473712652078 369938991619834582 323344622177294690) (.w4 9218668520738070 121528391041488918 50419706798877970 138137506410988786)) (.seq (.w4 191618263018181794 119838755239167886 243554815811063342 270433511462086214) (.seq (.w4 51308845662018986 775024733258866 6123264208994770 51439914925752322) (.w4 125329037713934194 118714289828990870 359657698885307766 102960066620762078))))) (.seq (.seq (.seq (.w4 351777048022158026 121530560059083354 57778316094677990 91555296316560250) (.w4 284789246540189106 169812173206923810 228636758200191579 38773420819158730)) (.seq (.w4 777889686028550 270577852469805058 75234772585614374 122092882930502282) (.seq (.w4 357553594343949818 51441770403014570 93242440899036174 182616759040157634) (.w4 175434628670491894 284785101732914306 405962467149687330 342907793606421782)))) (.seq (.seq (.w4 263391826536366702 329963368738655818 25133189013904094 53836480955751290) (.w4 99574919187858970 347140549497530366 78612622607715182 117877514298133338)) (.seq (.w4 175431042427720778 117166753101718658 405969678447217246 360923211190012687) (.seq (.w4 93382117453794550 94656545128295698 59473294813890302 113509111760226198) (.w4 323346606773047278 175290305000313926 405960134980864554 145316982237335535)))))) (.seq (.seq (.seq (.seq (.w4 263401323006722050 25131509490450774 141477128272810714 253258985227230298) (.w4 111817813675413194 243270802433576038 118160900707256162 274086260732273022)) (.seq (.w4 117173826766572698 100558745817255282 59368429000133630 175290352377728997) (.seq (.w4 62991560343364738 100559845353532238 373448568276454350 93382950708915026) (.w4 67072054073296490 90144231842842122 99576152053844770 175434856603392318)))) (.seq (.seq (.w4 141627692646342558 390064542647127194 323347418319366994 379501431280178234) (.w4 227364262257954098 5560300187656094 38780644870136358 318840782044464054)) (.seq (.w4 128568018520180174 346710408239978834 54959817063735914 359102694620204406) (.seq (.w4 102248184357006846 117877514298133914 182194714030442090 119700083666127402) (.w4 406103204552969650 94656544817786130 59473294813890302 113509107465258902))))) (.seq (.seq (.seq (.w4 122091998376824810 99575537575865170 57778298975101926 118864390380655478) (.w4 284789246293642498 50744120645758226 141796715361151086 184298638304159362)) (.seq (.w4 360369242055050770 360925680622175994 182616758942107674 175290304939365450) (.seq (.w4 91555296316560250 406103204614311170 180643942000078098 74803312661510) (.w4 12033835130103390 122382222043974958 328133149978471246 348689035549157294)))) (.seq (.seq (.w4 117877514283193210 91555296316556906 93382899194735138 169802818655295806) (.seq (.w4 425769715198668054 182194714194675454 406110411550427690 96624882316773403) (.w4 346850432762841674 405962467202241606 74664869146825591 327150367024812066))) (.seq (.w4 405969678323092758 2469259754705626 382035977506590034 405960890970746198) (.seq (.w4 117173827090328470 97182931643599454 53834385012762570 54115379118417002) (.w4 57775532904753734 116780493807887490 0 0)))))))
def a26 : List (Nat × Nat) := [(995,41875550140761962475235034236610396189),(898,42208100627662869646835772392407810077),(1615,5111679775356599523135301569724445),(2564,77077691902505086855815307),(1019,2676409323646513137752149751146023214186356765),(707,5111679775354865443613534591369245),(844,5111679775355935440348648025866269),(518,41875570509838855996944613983772614795),(1245,623992812456857261567030558865),(829,288947716289537530511487484101261624575952571826704704616211993095248409291437266084276193907950315872282)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 38 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28045004a0013ff27f64fe89fc93f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e7209c40607f48f6b151c2a185420a8014fa29d05360a6b14c4297052c8959125823bc44488510fe61af02ff85b30b64160c29e053a0a3211e022102cc03f007bc0a0010d01d601c400d8014 else 0x2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0c9418282e5058a0a941428265048a089410281e5038a021403) else (if page < 3 then 0x291a5230a45948a29125220a439486290a5210a41948229025200a3f947e28fa51f0a3d947a28f251e0a3b947628ea51d0a39947228e251c0a37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d else 0x299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5394a6294a5290a5194a229425280a4f949e293a5270a4d949a29325260a4b9496292a5250a49949229225240a47948e)) else (if page < 6 then (if page < 5 then 0x2a245444a88150f2a1c5434a86150b2a145424a8395062a0a5410a8195022a0253f8a7e94fc29f653e8a7c94f829ee53d8a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf else 0x2aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a825500a9f953e2a7a54f0a9d953a2a7254e0a9b95362a6a54d0a9995322a6254c0a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a345464a8c15172a2c5454a8a1513) else (if page < 7 then 0x2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315842b065608ac095802afe55f8abe957c2af655e8abc95782aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672aca5590ab195622ac25578aae955b2ab45564aac1557 else (if page < 8 then 0x2bbc5774aee15db2bb45760aeb95d62baa5750ae995d22ba25740ae795ce2b9a5730ae595ca2b925720ae395c62b8a5710ae195c22b825700adf95be2b7a56f0add15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d else 0x2c48588cb1116202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265840b07960e2c1a5830b05960a2c125820b0396062c0a5810b0196022c025800aff95fe2bfa57f0afd95fa2bf257e0afa95f42be657c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16552ca8594cb2916502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1b96362c6a58d0b1996322c6258c0b17962e2c5a58b0b1596292c50589cb131625 else 0x2d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969b2d345a64b4c16972d2c5a54b4a16922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b3996712ce059b4b36166b) else (if page < 12 then 0x2de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9a5b2cb6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b42d665ac8b5896b0 else (if page < 13 then 0x2e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c78b8e971c2e365c68b8c97182e2c5c54b8a17122e225c40b87970e2e1a5c30b85970a2e105c1cb8317052e085c0cb8117012e005bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f4 else 0x2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97552ea85d4cba917512ea05d3cba7174d2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d1739))) else (if page < 16 then (if page < 15 then 0x2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a else 0x2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd) else (if page < 17 then 0x308260fcc1f183d307860ecc1d1839307060dcc1b1834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c10981f303c6074c0e181b30346064c0c1817302c6054c09981230226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe else (if page < 18 then 0x31046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185f30bc6174c2e185b30b46164c2c185730ac6154c2a185330a46144c28184f309c6134c25984a30926120c239846308a6110c219842 else 0x31866308c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f311c6234c46188b31146224c441887310c6214c421883))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x32146424c841907320a6410c81990232026400c7f98fe31fa63f0c7d98fa31ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7418e731cc6394c7218e331c46384c7018df31bc6370c6d98da31b26360c6b98d631aa6350c6918d131a0633cc6718cd3198632cc6498c8318e6318c6298c4 else 0x329e6538ca6194b32946524ca41947328c6514ca2194232826500c9f993e327a64f0c9d993a327264e0c9b9936326a64ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b191532266448c889910321e6438c86190b) else (if page < 22 then 0x332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a660ccc11981330065fccbf197d32f865eccbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4196732ca658ccb1196132c06578cae995c32b66568cac995832ae6558caa995432a66548ca89950 else 0x33ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccb9996)) else (if page < 25 then (if page < 24 then 0x343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066804d0019ff33fc67f4cfd99fa33f267e0cfb99f633ea67d0cf999f033de67b8cf699e933ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d8 else 0x34c8698cd311a6134c0697cd2f1a5d34b8696cd2d1a5934b0695cd2b1a5534a8694cd289a50349e6938d269a4b34946924d241a47348c6914d221a4334846904d201a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a31346068bcd171a2d345868acd151a293450689cd131a253448688cd109a20) else (if page < 26 then 0x354c6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7134e069bcd371a6d34d869acd351a6934d0699cd331a65 else (if page < 27 then 0x35de6bb8d769aec35d66ba8d749ae835ce6b98d721ae235c06b7cd6f1add35b86b68d6c9ad835ae6b58d6a9ad435a66b48d689ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f1abd35786ae8d5c9ab8356e6ad8d5a9ab435646ac4d581aaf355c6ab4d561aab35546aa4d541aa7 else 0x36786cecd9d1b3936706cdcd9b1b3536666cc8d989b30365e6cb8d969b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36366c68d8c1b17362c6c54d8a1b1336226c40d869b0c36146c24d831b0536066c08d809b0035fe6bf8d7e9afc35f66be8d7c9af835ee6bd8d7a9af435e66bc8d789af0)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x37046e04dbf9b7e36fa6df0dbd9b7a36f26de0dbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c46d84daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236806cfcd9f1b3d else 0x379e6f38de69bcc37966f28de49bc6378a6f10de19bc237826f00ddf9bbc37746ee4ddc1bb7376c6ed4dda1bb337626ec0dd79bae375a6eb0dd51ba7374c6e94dd21ba337446e84dd01b9f373a6e70dcd9b99372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b83) else (if page < 31 then 0x383a7070e0d9c1a38327060e0b9c1538287048e089c10381e7038e069c0b3812701ce031c053808700ce011c0138006ffcdfe9bfc37f66fe8dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37d86facdf51be937ce6f98df29be437c66f88df09be037be6f74dee1bdb37b46f64deb9bd637a66f48de89bd0 else (if page < 32 then 0x38c67188e309c6038be7178e2e9c5c38b67168e2c9c5838ac7154e2a1c5338a47144e281c4f389c7130e259c493890711ce231c453888710ce211c41387e70f8e1e9c3c387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e else 0x395472a4e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e3918722ce451c893910721ce429c8439067208e409c8038fe71f8e3e1c7b38f471e4e3c1c7738ec71c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c64))) else (if page < 35 then (if page < 34 then 0x39ea73d0e799cf039de73b4e761ceb39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a2733ce671ccd3998732ce651cc93990731ce631cc439867308e601cbe397872e8e5c9cb8396e72d4e5a1cb3396472c4e581caf395c72b4e561cab else 0x3a827500e9f9d3e3a7a74f0e9d9d3a3a7274dce9b1d353a6874bce971d2a3a5274a0e939d263a4a748ce909d203a3e7478e8e9d1c3a367468e8c9d183a2e7458e8a9d143a267448e889d103a1e7438e869d0c3a167428e849d083a0c7414e821d033a047404e801cff39fa73f0e7d9cfa39f273e0e7b9cf6) else (if page < 36 then 0x3b5e76b8ed69dac3b5676a8ed49da83b4e7698ed29da43b467688ed09da03b3a766cecd1d983b2e7650ec99d903b1c762cebf1d783aec75d4eb81d6e3ada7598eb29d613abe7578eae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7530ea59d4a3a927520ea39d463a8a7510ea19d42 else (if page < 37 then 0x3be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db0 else 0x3c6478c4f181e2f3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a786cf0d1e193c30785cf0b1e153c28784cf091e113c20783cf071e0d3c18782cf051e093c10781cf031e053c08780cf011e013c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df1)))))) else (if page < 57 then (if page < 47 then (if page < 42 then (if page < 40 then (if page < 39 then 0x3cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f339e663cca7990f319e623cc0797cf2f1e5d3cb8796cf2d1e593cb0795cf2b1e543ca67948f289e503c9e7938f269e4c3c967924f241e473c8c7914f221e433c847904f201e3f3c7c78f4f1e1e3b3c7478e4f1c1e373c6c78d4f1a1e33 else 0x3d707adcf5b1eb53d667ac8f589eb03d5e7ab8f569eac3d567aa8f549ea83d4e7a98f529ea43d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e933d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e77) else (if page < 41 then 0x3e027c00f7f9efe3dfa7bf0f7d9efa3df27bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dce7b98f729ee43dc27b80f6f9ede3dba7b70f6d9eda3db27b60f6a9ed43da67b48f689ed03d9e7b38f669ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af0f5d9eb9 else 0x3eb87d6cfac1f573eac7d54faa1f533ea07d3cfa71f4d3e987d2cfa51f493e907d1cfa31f453e887d0cfa11f413e807cf8f9e9f393e707cd8f9a9f343e647cc4f979f2d3e587ca8f931f233e427c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e287c4cf891f103e1e7c38f869f0c3e167c28f849f06)) else (if page < 44 then (if page < 43 then 0x3f387e6cfcd1f993f307e5cfcb1f953f287e4cfc91f913f207e3cfc71f8d3f187e2cfc51f893f107e1cfc31f853f087e0cfc11f813f007dfcfbf1f7d3ef87decfbd1f793ef07ddcfbb1f753ee87dccfb91f713ee07dbcfb71f6d3ed87dacfb51f693ed07d9cfb31f653ec87d8cfb11f613ec07d7cfaf1f5d else 0x3fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd43fa67f48fe89fd03f9e7f38fe69fcc3f947f24fe41fc63f8a7f10fe19fc23f827f00fdf9fbe3f7a7ef0fdd9fba3f727ee0fdb9fb63f6a7ed0fd99fb23f627ec0fd79fae3f5a7eb0fd59faa3f527ea0fd39fa63f4a7e90fd11fa13f407e7cfcf1f9d) else (if page < 45 then 0x4048808d01120214040807d00f201d4038806d00d20194030805d00aa01440268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff43fe67fc8ff89ff03fde7fb8ff69fec3fd67fa4ff41fe73fca7f90ff11fe1 else (if page < 46 then 0x40ce8199032a06440c68189030a06040be817902ea05c40b6816902ca05740ac815502a205340a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a0294050809d0132025 else 0x416282c105720ad415882ad05520a94150829d05320a541488289050a0a0413e827904ea09c4136826504c2097412c825504a209341248245048208f411c8235046208b411482250442087410c821504220834104820503fa07e40fa81f103da07a40f281e103ba07540e881cd038a06d40d681a9034a068)))) else (if page < 52 then (if page < 49 then (if page < 48 then 0x4240847d08f211d4238846d08ca115422884450882106420a8411081a10041fe83f907ea0fb41f483e507b20f341e083b907520e841cc839506ca0d641aa8351069a0d241a28341067a0ce419a8331065a0ca4192832106320c44184830505fa0be417a82f105da0ba417282e105ba0b6416a82d1059a0b2 else 0x42d0859d0b3216542c8858d0b1216142c0857d0af215d42b8856d0ad215942b0855d0ab215542a8854d0a92150429e85390a6a14c429685290a4a148428e85190a2a1424282850109fa13e427a84f109da13a427284e109ba136426a84d1099a132426084bd097212d425884ad0952129424c84950912121) else (if page < 50 then 0x435286a10d3a1a6434a86910d1a1a2434286810cfa19e433a86710cda19a433286610cba196432a86510c9a192432286410c7a18e431a86310c5a18a431286210c3a186430a86110c1a182430286010bfa17e42fa85f10bda17a42f285e10bba17642e885cd0b9217142e085bd0b7216d42d885ad0b52169 else (if page < 51 then 0x43da87b10f521e943d0879d0f321e443c687890f0a1e043be87790eea1dc43b687690eca1d743ac87550ea21d343a487450e821cf439c87350e621cb439487250e421c7438c87150e221c3438487050e021bf437c86f50de21bb437486e50dba1b6436a86d10d9a1b2436286c10d7a1ae435a86b10d5a1aa else 0x445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee))) else (if page < 54 then (if page < 53 then 0x44dc89b5136226b44d489a5134226744cc8995132226344c4898112fa25e44ba897112da25a44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e else 0x45608ab9156a2ac45568aa9154a2a8454e8a99152a2a445468a89150a2a0453e8a7914ea29c45368a6914ca298452e8a5914aa29445268a49148a290451e8a39146a28c45148a251442287450c8a15142228345048a05140227f44fc89f513e227b44f489e513c227744ec89d513a227344e489c5138226f) else (if page < 55 then 0x45f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b89170a2e045be8b7916ea2dc45b68b6916ca2d845ac8b5516a22d245a28b41167a2ce459a8b31165a2c945908b19162a2c345848b0516022bf457c8af515da2ba45708add15b22b545688acd15922b1 else (if page < 56 then 0x467a8cf119da338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a31f46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f9 else 0x47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237446e68dc91b8a37046dc8dad1b5236946d08d9d1b3236546c88d8d1b0a35f46bc8d751ae235a46b28d611aba35646aa8d511a9a35246a28d411a42346468a8d111a1a34246828d0119fa33e))))) else (if page < 66 then (if page < 61 then (if page < 59 then (if page < 58 then 0x47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d else 0x48269045208240f481c9035206240b481490252042407480c9015201a40047fe8ff91fea3fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47da8fb11f5a3ea47d28fa11f3a3e647ca8f911f1a3e247c28f811efa3de47ba8f711eda3da47b28f611eba3d647aa8f511e9a3d147a08f3d1e723cd) else (if page < 60 then 0x48b6916922ca45848ae915922aa45448a69141227a44e4898912d2242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c1217a42e485a90b1215a42a4850909d21324254848908d210a420483e907920ea41c4836906920ca418482e905920aa414 else 0x49469289250a4a0493e927924ea49c4936926924ca498492e925924aa49449269249248a490491e9239246a48c49169229244a488490e9219242a48449069209240a48048fe91f523e247b48f491e123b247548e891cd238a46e48d891ad235246948d09199232a46448c69189230a46048be917922ea45c)) else (if page < 63 then (if page < 62 then 0x49c8938d27124e149c0937d26f24dd49b8936d26d24d849ae935926aa4d449a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a4 else 0x4a50949d29325254a48948d29125214a40947d28f251c4a36946928ca5184a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a4ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493bd27724ed49d893ad27524e949d0939d27324e5) else (if page < 64 then 0x4ad295a12b3a5664aca95912b1a5624ac295812afa55e4aba95712ada55a4ab295612aba5564aaa95512a9a5514aa0953d2a7254d4a98952d2a525494a90951d2a325454a88950d2a125414a8094fd29f253d4a7894ed29d25394a7094dd29b25354a6894cd29925314a6094bd297252d4a5894ad2952529 else (if page < 65 then 0x4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25764aea95d12b9a5724ae295c12b7a56e4ada95b12b5a56a else 0x4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896e92dca5b84b6e96d52da25b34b6496c52d825af4b5c96b52d625ab)))) else (if page < 71 then (if page < 68 then (if page < 67 then 0x4c6098bd317262d4c5498a531426274c4c989531226234c449885310261f4c3c987530e261b4c32986130ba6164c2a9851309a6124c229841307a60d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed else 0x4ce299c1337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd3192631) else (if page < 69 then 0x4d709ad935aa6b44d669ac9358a6b04d5c9ab535626a94d509a9d352a6a44d449a85350269e4d3a9a7134da69a4d329a6134ba6964d2a9a51349a6924d229a41347a68e4d1a9a31345a68a4d129a21343a6864d0a9a11341a6824d029a0133fa67e4cfa99f133da67a4cf299e133ba6764cea99d1339a672 else (if page < 70 then 0x4e329c6138ba7164e2a9c5138927114e209c3d387270d4e149c21383a7064e049c0538026ff4df69be937ba6f64dea9bc9378a6ef4ddc9bb5375a6ea4dd29ba1373a6e64dca9b91371a6e24dc29b8136fa6dc4db49b5d36aa6d44da69b4536726cd4d969b29364a6c84d8e9b1936226c34d829afd35d26b9 else 0x4eea9dd13b927714ede9db93b6276a4ed29da13b327634ec49d853b0275f4ebc9d753ae275b4eb49d653ac27564eaa9d513a8274f4e9c9d353a6274a4e8a9d113a1a7424e829d0139ea73c4e769ce939ca7384e6c9cd539a27334e649cc5398272b4e549ca539327254e489c8538fa71e4e3a9c7138da71a))) else (if page < 73 then (if page < 72 then 0x4f949f213e3a7c54f869f093e0a7c04f7c9ef53de27b84f6e9ed93daa7b44f669ec93d827af4f5c9eb53d5a7aa4f529ea13d3a7a64f489e893d0a7a04f3e9e793ce279b4f349e653cc27964f289e4d3c927914f1c9e353c6278a4f109e193c227834f049e013bfa77e4efa9df13bda77a4ef29de13bba776 else 0x506aa0c5417282d504ca09141128215040a07140d28195030a05d408280f501ca029404a807500aa011401a80150009ffd3fea7fc4ff69fe53fba7f54fe89fcd3f827ef4fdc9fb53f627ea4fd29fa13f3a7e64fca9f8d3f127e14fc09f7d3ed27d94fb09f5d3eb27d54fa89f4d3e927d04f9e9f353e627cb) else (if page < 74 then 0x5c18bf216dcaaca6078adb9808b2f2688cd2395f3af9d5e22aee544ea89a5126a241443a8865108a20d43fa87e50f6a1e943ca87850eea1d943aa87250dea1b1435a86950c6a18942fa85e50b8a16d42d285950b0a15942a2850509ea139426a84c5096a121423a8425080a0fd41f283d5078a0e541c2837 else (if page < 75 then 0x57bccb198842a0e5e16ada563fac0a5840a5b18752ea56132ae41a0eb0046440d2b19ec34ad5852cd9191bac0754f2c6614d1309e67a8ac0d7d9b1df68fac08d52fabec6716a86d7912e73598aca7d8f4b3d06182a4318742a315d70bc1994aaa5667e2cefd772b3ea56a0bd2d7a733dc62c2ca3149a2f57 else 0x2c405bc0ac25627abc659fccc1d7a92c8559ccb211515b1a7)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10499 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10499)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 13, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<4813) : wantedMask i=outRhs i := by
  by_cases he0_38 : i<2432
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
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
            · by_cases he26_27 : i<1728
              · have h := outPg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases he28_33 : i<2112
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
            · by_cases he36_37 : i<2368
              · have h := outPg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
              · have h := outPg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
        · by_cases he38_40 : i<2560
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
            · by_cases he45_46 : i<2944
              · have h := outPg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := outPg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := outPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := outPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
          · by_cases he49_50 : i<3200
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
            · by_cases he55_56 : i<3584
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := outPg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
    · by_cases he57_66 : i<4224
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
      · by_cases he66_71 : i<4544
        · by_cases he66_68 : i<4352
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · have h := outPg67 ⟨i-4288,by omega⟩
              rw [show 4288+(i-4288)=i by omega] at h
              exact h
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
            · by_cases he74_75 : i<4800
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
              · have h := outPg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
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
