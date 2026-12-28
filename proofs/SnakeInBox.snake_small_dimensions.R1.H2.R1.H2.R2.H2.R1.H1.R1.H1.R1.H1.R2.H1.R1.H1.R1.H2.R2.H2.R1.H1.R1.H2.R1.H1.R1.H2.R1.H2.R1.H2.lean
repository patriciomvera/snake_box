import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 37).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 21 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3600d703480d1033c0ce03340c803180c503100bf02f80b202b80ac02a009a0254094024c0920244090022c08a0224088021c086021407a01e406a017c05c016c0560154054014404d01280490120044010c042010003e00f403c00ec02f00b002b00a0024006c01a00640180058014 else 0x6b41a506901a3068819b0664198065c194064c192064418e063418b0618185060818105dc17405cc17205b816c05ac1660590161057815c05681570544150053c14d052413c043410c042c10a0424108041c104040c10204000ff03ec0f503bc0ee03a00e703980e403880e103740d9) else (if page < 3 then 0x9ac26709982650984260096c25a0964258094824f093824d092024208e823908e023708c423008bc22e086c2190858211083420807ec1f907d41f207bc1ee07b41ec07ac1ea07a41e507901e307881e107801d9075c1d6073c1ce07301cb07281c907201c707181c507081c006fc1b9 else (if page < 4 then 0xd8c3620d843600d7c35e0d483500d383420cf833d0cdc3360cd43340ccc3310cc032f0cb83280c9c3260c943240c5c3160c543140c4c3060b542d20b402ce0af82b70ad82b50ad02b30ab02ab0aa82a90aa02a70a882a10a8029f0a7829d0a5c2960a542930a1827909dc27109b426c else 0x10f843d10f043b10e843910e043710d443410cc43210c443010bc42d10b042b108041b1060416103040b102840910203fb0f683d80f5c3d60f4c3cc0f083c10f003be0ef43b90ed43b40ecc3ad0eb03ab0ea83a90e7839d0e643960e283890e203870e183780ddc3750dcc36d0da8367))) else (if page < 7 then (if page < 6 then 0x13904e313784d9135c4d6132c4c213044c012fc4be12ec4ba12e44b612d44b412cc4b212c04ae12b04ab128c4a2128449c1260496124c492124048e1224488121c48311f847d11f047b11e847911e047611d447411cc46b11a04631180451114044f113844d113044511104431108440 else 0x163858a161c58315e457815dc57615b456915a05671584560157855d1548550153854d150454014fc53e14f453c14ec53a14e453814dc52f14b052a14905141444510143c50e143450c142c50a1424508141c505140c4ff13ec4f813d44ef13b84ed13b04eb13a84e913a04e713984e5) else (if page < 8 then 0x193864d193064b19286491920647191464118f863318c863118c062f18b862a18a4628189c625188461a1864618185c60d1830606180460017fc5fe17ec5fa17e45f817dc5f417c85ee17b45ea17945df17785d917545d117405cf17345ca17205c4170c5c217045bb164c591164058f else (if page < 9 then 0x1cd07321cc47301cb872d1ca07251c8c7211bc06ef1bb86ed1ba06e71b986e51b906e21b846d71b486cc1b2c6c71b146c41b006bc1aec6ba1ad86b41acc6b21ac46ac1aac6aa1aa06a31a686961a546941a106831a0867c19c46691998660197465c1968659195865519506531948651 else 0x1f5c7d61f507d31f487d11f407cd1f307cb1f287c91f207c71f147c41f0c7c11f007be1ef47bc1eec7b91ed87aa1e5c7961e547941e4078f1e3878b1e287891e207861e107831e0877f1df877b1de87791de07771dd07661d8075f1d7875d1d687591d607561d4474f1d2c7471d0c738)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x22f08bb22d88ad22b08ab22a88a922a0899225088d221c884220c87321c887121c086f2180854214c8522144850213c84a2120847211884520e483620d483420ac82a20a4828209c8262094824208c8222084820207c81d206c8162054813203c80e203480c202c7f51fbc7ec1f707d8 else 0x256495725589552550950253c94d250093d24e493824bc92e24b492c24ac92a247891d247091b2468919246091724589152450913244890d240490023f88fd23e88ef23b08ea23a08e723908e223808df23748db23688d923608d623548d4234c8d223448d0233c8ce23348cc232c8bd) else (if page < 13 then 0x28bca12283ca0e2834a0c2828a092820a0727c09ed27b09e927a09e727909e0277c9de27649d8275c9d627509d227449d027389cc27049ba26e49b526b09ab26a89a826949a0267899d267099b2668998265c9962654994264c98f25f897d25f097b25d49662594961257495c256c95a else (if page < 14 then 0x2dc4b6f2db4b672d94b602d5cb4f2a3ca8d2a30a8b2a28a882a1ca862a14a842a0ca822a04a7f29f8a7d29f0a7b29e8a7929e0a7729d8a7529cca7229c4a7029bca6e29b4a6c29a8a6929a0a672998a642988a612980a5f2978a5c296ca5a2964a582920a472918a452910a432908a40 else 0x3164c573154c51313cc4d312cc49311cc4530fcc3d30ecc3930dcc3530ccc263090c223044c0f3034c073014bfd2fecbf92fdcbf32fb4be52f84bdf2f74bdb2f64bd32f2cbc72f14bc32f04bb82ec4baf2eb4bab2e8cb9d2e6cb992e5cb952e4cb912e3cb832e04b7b2de4b772dd4b73))) else (if page < 18 then (if page < 16 then 0x351cd443508d4134fcd3d34e0d303498d173454d133428d0033fccf833dccf633d4cf133c0cef33b8ceb33a8ce93398ce53390ce13364cd4333ccbf32b4cac32acc97324cc913234c8b3214c833204c7f31f4c7b31e4c7731d4c7331c4c6f31b4c6b31a4c673194c633184c5f3174c5b else (if page < 17 then 0x3730dcb3728dc93720dc73718dc53710dc33708dc13700dbd36f0dbb36d8db136acda8369cda6368cda23684d9f3664d973654d933644d8f3634d7d35e4d7735d0d6e35b4d6c35a4d68359cd663594d64358cd623584d60357cd5e3574d5b3568d593560d573558d54354cd523544d4d else 0x3b5ced63b54ec73b14ec13afcebd3adceb53ab4eab3aa4ea73a94ea13a7ce9d3a6ce993a5ce933a44e8f3a34e8b3a24e853a0ce8139fce7d39ece7339c4e6f39b4e6b39a4e67397ce573904e283850e0e3830df23790de33780ddf3778ddc3760dd73758dd53750dd13740dcf3738dcd)) else (if page < 19 then 0x3da0f623d84f5d3d70f5b3d58f533d44f4a3d10f433cfcf3e3cf4f3c3ce0f373cd8f353cd0f333cc8f313cc0f2f3cb8f2d3cb0f2b3ca8f293ca0f273c94f243c8cf1e3c64f163c54f143c20f023bf0efb3be8ef93be0ef63bd4ef43bccef23bc4eee3bb4eec3ba4ee83b9cedc3b6ceda else (if page < 20 then 0x4000fff3ff8ffd3fe8ff93fe0ff73fd8ff53fd0ff33fc8ff13fc0fef3fb8fec3facfea3fa4fdf3f68fd93f48fd03f30fcb3f28fc93f20fc53f10fc33efcfbe3edcfae3eb4fa73e98fa43e8cfa13e80f9f3e78f9d3e70f983e5cf963e48f8c3dfcf7e3de0f723dc4f703dbcf6e3da8f69 else 0x41610574159055414d0524145050413d04e413504c412d04a4125048411d0464115044410d042410103f40f903d40f103b40dd03640c503040b502c40a5028409d02640910234089021408101f407501c406d01a4065018405d0164055014404d012404500a4025008401d0054011001))))) else (if page < 32 then (if page < 26 then (if page < 23 then (if page < 22 then 0x43990e443890de43710da43590d1433d0cd43210c643150c343050bd42ed0ba42e10b442cd0b142c10ae42b10ab42a90a8429d0a642950a242850a0424d091424108c422508841f907c41ed07a41e507841dd07541d106f41b506a41a50664195064418d061418105f417505b4169059 else 0x45ad16a45991654589160457d15e457115a456115745511524545150453d14e453514b45251484515143450513f44ed13944d513344c512f44b11284499124448d120446d119445d1164451110443910d443110b4429108441910344050ff43f90fd43e50f743d50f243c10ee43ad0e8) else (if page < 24 then 0x47751db47611d747551d347451cf47391ca47251c747151c347091bd46ed1ba46e51b846dd1b546cd1af46b51ab46a91a946a11a746991a546911a0467d19d466d199465d1964655191463d18d463118b4625188461d185460d182460517f45f517b45e517745d517445c917045b916c else (if page < 25 then 0x49a926949a126749992644989261496125749552534945250493d24e4919244490d242490524048ed23a48e523848dd225488d221488121f48752194855214484d212484520f4835208481120248011ff47f91fd47f11f647d11f347c91f047b91ec47ad1e847951e4478d1e247851df else 0x4c513124c3930a4c253084c1d3064c112ff4bf12fb4be92f94be12f74bd92ef4bad2e94b9d2e54b8d2db4b692d84b5d2d64b512d24b2d2c94b212c64b152c44b052b94add2b64ad12b24a9d2a54a912a34a8929b4a652974a5528b4a292894a1d2864a1527c49e927849d927549d1272))) else (if page < 29 then (if page < 27 then 0x4ed93b14eb13ab4ea13a44e8939d4e7139a4e5d3934e4538d4e293884e0937f4df537b4dd13734dc93714dc136a4d9d3664d953644d893604d713584d593554d513524d3934a4d213474d193444cfd33d4ced3394ce13374cd93304cb932c4ca93284c893204c7d31e4c753194c61316 else (if page < 28 then 0x50ed43a50e543850dd43650d543450c943150bd42e50b542c50ad42a50a5428509d4265095424508d4225085420507d41e507541c506d41a50594155045410503940b5029409502140750194055011403500940150013ff4ff93fa4fd13f24fc53f04fbd3ee4fb53ec4fad3ea4fa53ba else 0x528149f527949b52614955251493523d48c522d489522148752194855211483520948151fd47e51f147b51e947951e147751d947551d147351c947151a946951a14675199465518145f517945d5169459516145751594555151453514144e513544c512d44a5125442510543e50f543c)) else (if page < 30 then 0x53f14fb53e14f753d54f453cd4f253c54f053bd4ee53b54ec53ad4e953994e4538d4e253854e0537d4de53754dc536d4da53654d8535d4d653554d4534d4d253454d0533d4c653094bf52f14b952e14b752d94b552cd4b252c54b052bd4ae52b54ac52ad4a952a14a752954a452894a1 else (if page < 31 then 0x561d583560157a55e157655d557355c556d55b15675595560557d55b554154b5529549551d545550153f54f553254c552e54b152b54a9528549d5265495524548d5225485520547d51d5465518545951554515135449511544150f543950d543150b5429509542150754195035409501 else 0x58a5628589d624588961f587961d58596135849610583160b581d6055811603580960157f15f957dd5f357c95ee57a15e3577d5de57495d157395cc572d5ca57215c757115c356f15b856dd5b156b55ab56a55a7568d5a0567d59e567559b5665598565d5965655592564558e5635588)))) else (if page < 37 then (if page < 34 then (if page < 33 then 0x5bb16eb5ba96e95ba16e55b916e35b596d45b396cd5b316cb5b196c45b096c15af96bc5ae96b75abd6ae5aad6a55a756925a316895a116835a0968159f167b59e167759d967059b1669598965f597565c596d65759596545949651594164c591963c58ed63758d963558c962f58b962a else 0x5ee57b35ec57ae5ead7a65e617975e4d7925e4578f5e397895e217875e197845e0d77e5de97795ddd7765dcd76a5d917605d597555d5174e5d357495d217415cf973d5ce57325cc572f5cb172a5ca57285c9d7235c6d7185c597125c3570b5c297035c016ff5bed6f85bd56f35bc16ee) else (if page < 35 then 0x613584a6125847610d842610584060f183b60e983960d983560d1833609d825608d8226085820606d815605180e602d809601180260058005ff17f95fe17f75fd97f55fd17f35fbd7ee5f9d7e65f8d7e25f817df5f757d75f557d15f417cf5f397cd5f2d7ca5f257c65f157c45efd7ba else (if page < 36 then 0x65919636589960657195b654994f653194b65299496515944650d94164c592c64ad9256485913644190c641d90463fd8f363958d663458ce632d8c762ed8b162bd8ab627989c626d8926245890623d887621188361fd87a61d587161b586b61a9866618d860617d85e617185b6161852 else 0x67f19fb67e99f967e19f667c99f167bd9ea679d9e267799d967619d567519d267459cf67359cc672d9c867199c567099c066f59ba66e59b866d99b266ad9a966919a1667d99c6659993664198f663998c662d98a66219856611983660997f65f997865dd97665cd97265b596b659d965))) else (if page < 40 then (if page < 38 then 0x6d49b506d2db4a6d21b476d0db3e6ce1b206c41b0c6c21b076c01aff6bf1af46bb1aeb6b75ad96b5dacf6b39acd6b25ac66b09ab96ab1aa86a69a926a11a7d69e9a7969d5a7469b9a5f6951a536945a4a6915a446901a3f68e9a3968cda236889a166841a0e6829a096819a0567fd9fd else (if page < 39 then 0x6ffdbfe6ff1bfb6fc9bf16fbdbee6fb5bea6f9dbe26f7dbde6f75bdc6f61bd76f59bd56f51bcf6f39bc96f21bc76f19bc56f0dbb86ed9bb36eb9bac6eadba36e89b9b6e5db926e3db8d6e2db896e19b826e05b7e6df5b7c6dedb786dd1b726db5b6c6dadb696da1b676d99b5e6d59b53 else 0x7525d447505d4074f9d3d74ddd3474b9d2c74a5d217459d157439d07740dcf473c9cef73b5ce87389ce17375cdb7345ccf732dcc97321cc0728dc9e7255c907221c8671f9c7c71e1c657191c617171c507135c4b7129c4470f9c3870cdc29709dc18705dc13701dc06700dc027005c00)) else (if page < 41 then 0x779dde5778dde27779ddc776ddd8775ddd67755dd27745dcd772ddc97721dc77719dc57711dc37709dbe76f1dbb76dddb676d5db276bddab7699da57691da37671d99765dd95764dd7e75f5d7a75e5d7475cdd7275c1d6f75b9d6d75a1d667591d637581d5b7569d53753dd4e7531d4a else (if page < 42 then 0x7971e5a7965e587959e54794de527945e507939e4d792de497921e477919e457911e437909e4178fde3c78e1e3778d1e3278c1e2d78b1e2b78a5e277899e21786de1a7861e177859e15784de11783de0a7821e077819e0177fddfe77f5dfc77eddf577d1df377c9df177c1def77b9de8 else 0x1ec87a5de8279ade637989e617981e5f7979e5d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2699 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 64, refAt (2432+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg39 : ∀ i : Fin 64, refAt (2496+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg40 : ∀ i : Fin 64, refAt (2560+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg41 : ∀ i : Fin 64, refAt (2624+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg42 : ∀ i : Fin 11, refAt (2688+i.val)<7881 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2699) : refAt i<7881 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2827, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2699) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2827, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121952661113481757 73538307746893198 128565093645486950 363604189838905102) (.w4 132929317348878891 291654855820254298 9077570174387294 378524029940336094)) (.seq (.w4 379501813594787086 261850096815506298 97189786539468426 59746291556617118) (.w4 72557702232475274 71711662406830082 291267822231158894 255375961785044550))) (.seq (.seq (.w4 367677377713220118 122093492976032866 375279482780720678 379123147782424618) (.w4 366139753838617049 373030152510571350 363183957290587350 98871897462607130)) (.seq (.w4 295200083816286218 95352708580312714 304346628951838114 159109453880566338) (.w4 367688256997232394 121956852886346850 375279482922405262 363606839691249706)))) (.seq (.seq (.seq (.w4 47790356806019607 174031986787165182 30478477655743402 121387408752321682) (.w4 122937278031402222 46239920938225034 178528263774342466 11753249177410658)) (.seq (.w4 21850997277787018 120261934018134030 52004007599474246 167975945636088278) (.w4 104084179578719514 251155159743399286 255655095784506658 31457073120486490))) (.seq (.seq (.w4 120260190502290807 88595973615191638 167971517397927290 320819911711986918) (.w4 119136253232227258 286897087545547906 118712189862617234 378939378950407542)) (.seq (.w4 65100234849853578 98871553825376606 97040708083583282 88034861739345810) (.seq (.w4 58900470735374858 258615127260595866 59322644546389646 256220399609913802) (.w4 271561275468746126 102670241966263622 46239929409018862 121010151895935122)))))) (.seq (.seq (.seq (.seq (.w4 640897198136733 336293836910832110 296044929673538078 105906774678505462) (.w4 255375961785048310 122097590157249902 123641016767290918 304313326837504994)) (.seq (.w4 123641575170708690 256220399701404182 378489860479855018 45810742154166382) (.w4 41316879100062207 324901895699235426 120265296969794406 64390667573858222))) (.seq (.seq (.w4 121960434926296670 95357450342699430 114773485569772986 303226484569443695) (.w4 30612141322967943 76782726086984290 379396806061133146 303088048860759377)) (.seq (.w4 86910512331031786 121956599598098486 123643580942324918 178106794122480138) (.seq (.w4 86879465211237574 348821569454016646 212774844965402 45810742082864466) (.w4 348858742293861318 288873863184449697 122093462784123302 122794148106146214))))) (.seq (.seq (.seq (.w4 348823557921770938 90425900106978502 348864145546875846 73020999541297) (.w4 347138397495958810 348821487697209722 57925019212125070 100705517915804870)) (.seq (.w4 67627866032246182 122093492903283210 135324792501505350 95353395867756690) (.w4 363599074532860502 273103456337700539 107880398278033870 187113564145002654))) (.seq (.seq (.w4 31325633999996526 72411811053112694 116744789675018950 59324624525920710) (.w4 304348566016172630 186692408201780714 379082126627901862 255660868310207814)) (.seq (.w4 375280234527267950 379123147939843470 31463863171093361 144478574583811454) (.seq (.w4 122093492975506382 378384279419063714 122093493062271866 325149428737443094) (.w4 29908067274655246 323489869682900994 31315687070040662 142923702019360626))))))) (.seq (.seq (.seq (.seq (.seq (.w4 251857172376132406 356140026176153274 95352708863172806 256081277061762466) (.w4 376687613580745842 70020033726061666 59463798683667366 58759698924242582)) (.seq (.w4 45810742054952426 88746073117272158 327431214961076311 366269887083614275) (.w4 29916588598820866 167692520589689294 187684275065132250 146167265530287050))) (.seq (.seq (.w4 121959678910861738 122795668415909262 304347861641537418 102679081245416562) (.w4 104921590772599546 100284469256588766 146448852352180802 269443731840371142)) (.seq (.w4 123640853728140842 59464275468558794 256220399609906838 116603140804812330) (.w4 88744021144438790 111396678192695818 61864960276891594 323348156961328758)))) (.seq (.seq (.seq (.w4 31737762046485098 121950629541511170 135604493609147482 310017304400169786) (.w4 292807542235006913 101123473912433550 135883812674775403 159107787211483498)) (.seq (.w4 105915510833614266 45821268822133478 258890743853023874 255094491099897018) (.w4 256074830128031418 271561266739747954 378207461971143122 351633570460272238))) (.seq (.seq (.w4 99723379006968774 309274403844851354 100840457072872086 146024561167900138) (.w4 186552392154418950 367688257147573438 121956852886346850 378099554014669226)) (.seq (.w4 290834043329227287 363605783264568618 48766345043683003 14008398829654874) (.seq (.w4 91552521625864390 75332819172133390 176555606644164826 296043271763986250) (.w4 21603833786993458 329818306108392118 244538853047738386 277186209548150458)))))) (.seq (.seq (.seq (.seq (.w4 189084627537433822 366243590150493434 164427749728131934 294636442305103930) (.w4 174304240552447334 10347901240279710 351858758452586 54537432497849766)) (.seq (.w4 41589201272112562 78565732713778 288872201355205626 269030886871079782) (.w4 310546938285466218 357547392604511498 122093492848108126 122799194539892422))) (.seq (.seq (.w4 72412399212760506 330525803263101038 275918979191344038 118019089367895002) (.w4 122654514305371246 30052322449624390 59464632146138078 256221885506455190)) (.seq (.w4 100284469256590590 271701944223343170 97325730669858586 329792580666465378) (.seq (.w4 70375234413702 268887185898144358 343477405931741258 79730086305441886) (.w4 65659426367279682 273525484293662762 119982378972154674 102670241894826574))))) (.seq (.seq (.seq (.w4 188943666738302394 75614294211104026 26390712327931962 42020381776743794) (.w4 176564028971884970 294353902454768958 108019099767341186 11338759071666866)) (.seq (.w4 24419412418822758 70375197442582 244679650704958622 121960443511380774) (.w4 187955605298941326 124908294132927906 100277704664222614 119560097863895910))) (.seq (.seq (.w4 189081732729481362 363603103148477710 339669938903223091 50741252741727674) (.w4 188943774015621514 78041314643969467 121952330137013218 775113894366650)) (.seq (.w4 285072787080813426 252132784566768306 247909599221586946 159534402102437410) (.seq (.w4 51626570017479778 50881741081610409 46795788304065630 346988279937697070) (.w4 1327 0 0 0))))))))
def a0 : List (Nat × Nat) := [(2699,8965444075287093207165402945749050),(2687,3855428274844632773495156430443840011642890692629105887064436755751235958952943558662),(859,4088834381735106175099193163154368174417462407151491146609220189775153453416989166278295307796492),(1761,18943649127923032303686519481490784260),(2695,11802324531947870733950121190668488311336912607299596116393988),(2581,16308016241984117399709),(1040,1094412444351384663361098997788),(1130,281787865192897127659282015404476119285790),(2650,344403144364581152815443493729627104510048),(2693,190087289608428001356000126207710061959226394216112134),(2478,849309905892007142102891418476711150217935209915737676822803092914180),(2602,103679241665810252003822116892586949478215642165583010193840586756),(2202,57450358204905529296631789942073064280802079106112443029509798328260798586886),(2066,586431502233294074269754139852518495479093399656773469545872196943876),(716,10123630083497427577872844961952421775845195824532145818096205058272595527329549092567620197122672359400269631133810740568070),(554,24609058929767220011340737629528322582286498735530237081419840),(366,45592549562272340001281776254171019290273136597432534264762632186768136340157387314853104416895115888059021461942617075856181838479745925124),(331,47918774202339144547765488132805160640345245666502811180272425124299863804299430797751284751399409089080902285616943462605165277412558225413)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 51589104946061041 269029185947109338 119423698210459074 277186209310646890) (.w4 122804679367131778 107315184655732154 75930084818750142 124906348479842382)) (.seq (.w4 106757805292987570 118014150034261642 102671199750524318 178948633567897746) (.w4 59322666058327946 189088634876791446 308570003658181902 136031074180734062))) (.seq (.seq (.w4 378094232612177962 375284314860623050 247215604388178014 71418865328674) (.w4 168393755601338902 296044951277471914 85077776768900702 17382027016609966)) (.seq (.w4 365425805666094462 159534402102562186 122804679367131778 96760298243820986) (.w4 98871287775561738 189083948838749834 97322217593048334 59464632146138078)))) (.seq (.seq (.seq (.w4 95357940046038678 256081276952709922 378099081630261706 375284314860621594) (.w4 79183266818142 118571890155136294 16256092626815666 309557244681985290)) (.seq (.w4 188944559977867114 117597040111719390 70019943531220446 100279233637327046) (.w4 73537148108737174 22597783880272590 188663471660146154 379084883949851870))) (.seq (.seq (.w4 256220412481972434 378099554250460554 249045436727011422 54676872885511326) (.w4 48767088098738182 150660763357348706 87189307210666142 152632509874768466)) (.seq (.w4 152915887565639810 118713988082149470 150802815105664763 152922690791867262) (.w4 118012127402201342 104366934462500110 122093492975902918 97324635503399154))))) (.seq (.seq (.seq (.seq (.w4 152490466665894122 93383096994959618 59322666063169990 365426681718311674) (.w4 373915774956408962 7529814307832045 6545115695612226 79732385055179618)) (.seq (.w4 87197691051706626 57925019296007038 365851342374113534 73959802938402282) (.w4 120403625318092106 309563257631351598 150949406716137426 152633532119066834))) (.seq (.seq (.w4 122798133803946114 93381748147948322 99715712506595782 356419482463569986) (.w4 63263419041914138 59464550498110770 95357940046038678 152351301353022018)) (.seq (.w4 378099081596838346 375284314860621350 124906769427638659 31317735791069066) (.w4 347140424942030198 68189243786331898 123639698241555218 122796368718400290)))) (.seq (.seq (.seq (.w4 269451338455516822 153196645309942478 152352989175156974 255660868310215190) (.w4 375280234527267950 379123147939843470 55944077212321193 54404284470987122)) (.seq (.w4 249183323118965618 301678342109201278 31737869417521034 21745408698811154) (.w4 178806989692929562 45820745067074518 124908109474759298 178249472984164094))) (.seq (.seq (.w4 356147297721191318 95499802679249698 121956848590986482 243975877341551366) (.w4 104927934632631666 98869895953713938 271701944039573130 363598434413120206)) (.seq (.w4 22167118681375507 31464103648502142 22589765172013586 178531227375307274) (.seq (.w4 27664204601560522 271556709904358498 104927891661987178 59322666067364550) (.w4 74803768264559354 269443749020764510 102670241966267946 253116383870747411))))))) (.seq (.seq (.seq (.seq (.seq (.w4 45810682020430442 308570690691728002 3142815813934190 29907633591094570) (.w4 36803822023541774 351845871846938 187824870817596878 124908109708596430)) (.seq (.w4 100286543891205438 326160085181074850 97322217413739282 121956848590989522) (.w4 264945750088559018 266494528293903122 59464791081295258 58759698924242582))) (.seq (.seq (.w4 363606839848672746 187110574839202579 122937269240533046 114782290249459710) (.w4 321520227715319682 31740012357553498 17803294443643166 54958652786278686)) (.seq (.w4 122796368430703138 304345507953321702 186834708944724546 256079662213038866) (.w4 264949774472780914 266494528293903122 99715197354843546 271701944040097434)))) (.seq (.seq (.seq (.w4 288688618362317306 329405998013286878 31884576864672678 31463940420732434) (.w4 102677144240990730 90424525701187626 327431214999344318 250865984173580426)) (.seq (.w4 74804549919509946 104922759050758906 59885615973729962 367684911098431110) (.w4 375280234527267938 378099549859024270 379084561947368198 342908627974128403))) (.seq (.seq (.w4 57914827253948982 96344463832715030 367399188677591118 98034211485723162) (.w4 105766118808947386 296045152965953170 118856865596903850 271415968121035886)) (.seq (.w4 255094143196536358 258753670092102746 22596168815418558 125021639373294286) (.seq (.w4 118580355529778782 345730129248193202 59183341611322082 373027889131490210) (.w4 58058360863918902 256075487278728814 271561266739616882 258894506364836946)))))) (.seq (.seq (.seq (.seq (.w4 345764626451073742 52713759306614337 345730846641953642 6264070260065894) (.w4 633342349608090 21603876645568518 102679561983820362 135319784438564906)) (.seq (.w4 367677532415528718 122101223792122978 243976521566595578 379084561948810610) (.w4 146860486377767699 306599884762320342 120260680025181182 121949663150149058))) (.seq (.seq (.w4 95357742473353990 298054617948687802 168401963308098285 120123928182326102) (.w4 297309990944836970 83397925030274310 176558960939697958 121527351652188754)) (.seq (.w4 189090460121112854 118019467480728454 84372126532832526 98870566018025550) (.w4 99715785502427146 21744524005936038 60033921414530586 123637894312953482)))) (.seq (.seq (.seq (.w4 59887548742961954 73538470899549830 308576231412140750 188664317845242498) (.w4 27663375526597854 256220412481972434 271561275468753322 243975877341555194)) (.seq (.w4 379084561948810610 120411857374259294 150950768399425214 20619959776126866) (.w4 63264453896118558 21744485322263314 100279233582270106 59324598789546582))) (.seq (.seq (.w4 269451338455525094 127442457913787670 152352989178695938 265227929574507282) (.w4 379084510388099862 367680315780308522 121956852886346850 53949182254197162)) (.seq (.w4 290694950833947494 57071403071242246 177974096923398194 253831298318674278) (.seq (.w4 193591946687619646 375815847891632770 185986315294802950 121956835703725086) (.w4 379048682660233858 100278546681110118 256079661985106742 353078666))))))))
def a1 : List (Nat × Nat) := [(446,120294539230241169366663302),(2686,345766765546482931960006847661945659834385),(1732,2832475066947795847158197463366151188808605708),(2693,1165232817886199524562120760827306561242655794436775363120695047078839040676601869511195087457155278969118726)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 322929913240955413 246791984319634670 45817510897461474 378489860308017726) (.w4 308429820060044130 325459172351974167 494378697952158 372886159441725442)) (.seq (.w4 243978067783130734 177965313604528662 255657088971251714 308433951940353134) (.w4 246790712988869594 45810741870400894 117026770637266158 114493239220183778))) (.seq (.seq (.w4 177968238486293302 116285194877869154 107886776301980926 188379479752248502) (.w4 57914320762246094 96054734052462046 40745244829327039 246790713068421126)) (.seq (.w4 361635938197284958 88596652269439194 54818919551044958 30611857613981010) (.w4 124633386228319466 109566709619166178 59744895707842634 268881391816738442)))) (.seq (.seq (.seq (.w4 59182315091724306 122522203554652586 145882758499212910 257484919660552970) (.w4 100278546627107978 256079661985106742 366453187505628122 99300518017960717)) (.seq (.w4 260579207144344766 350651075047104791 377109830466872350 71567214054280094) (.w4 298021263311576686 175994284401961134 255653275040289730 118438342660660334))) (.seq (.seq (.w4 244398102745522750 22590611181738854 121529752752686358 366453686006383486) (.w4 30472331331703629 188381592792272250 244394400277007162 146339605491686182)) (.seq (.w4 164032246434302141 188097004270195362 257342086012802282 58901832536106342) (.seq (.w4 315612182152284162 79308257031561494 307590476016979390 9781614115759406) (.w4 70375187353002 5700046525498954 67345239677544890 178390150235751430)))))) (.seq (.seq (.seq (.seq (.w4 248620497914238118 379080133618641070 118860761137487550 253542307099778146) (.w4 244259765953436718 22590611181738786 71541398363374870 167383241302679150)) (.seq (.w4 121387017942796418 10063716398867974 351863099425106 251998051408741542) (.w4 366418531460914970 88033508834486142 186274550682027674 122937277810805562))) (.seq (.seq (.w4 308429820182072714 67350419630793690 375885743311098818 314479732421109933) (.w4 288308190336589534 253827797871041634 193591946758660670 353465398886679)) (.seq (.w4 268464956021605950 219655599621718 122803056001617330 363602832620854446) (.w4 76634876049920063 80439946530195162 74390154355345994 58901063472711934)))) (.seq (.seq (.seq (.w4 146305104145483418 58059898509134302 256212896167429742 322931579688524838) (.w4 67345647763002750 330487106842465218 118714036698418578 104640545579272178)) (.seq (.w4 100136520496122618 56650642349034250 280139712430546386 314487983100723206) (.w4 258327407330658982 256220412481965362 246790713048505382 363597356392056874))) (.seq (.seq (.w4 346992008026957231 366693710011238182 90426080675958066 44272536998610810) (.w4 86913836635722390 18331589526227466 120262522565231850 19071551350178286)) (.seq (.w4 41599135526489558 123364957910539154 88033509068185306 256082217635088026) (.seq (.w4 244400503618739246 67350419632888618 255655078667823546 123361413570201642) (.w4 99152771277334278 60027766542764034 93662604589074074 92678481584523870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 186271746015299958 339392265006286450 375839761182430090 118864046863747594) (.w4 253827879475289186 22590611181741018 375288051482166550 105344700107303122)) (.seq (.w4 114633714445781786 80434297555487398 59464438616368590 100981860259929822) (.w4 120268720222571870 243828332199609966 17527261472037934 35396554325295714))) (.seq (.seq (.w4 5699870457932074 244253538368159894 121952648106410626 185984717596853526) (.w4 58901204055071842 92678112217336134 279297147050595150 14145399641543906)) (.seq (.w4 167837991193739858 178392499814603750 279759320067806102 99293847934143241) (.w4 117588883899491598 314486454018708714 256220481056737958 193594270322465830)))) (.seq (.seq (.seq (.w4 123786422982744986 284792699435256135 44267689010989534 366418531606531422) (.w4 59464438608365822 47226122582302430 123075232096257586 24560175974515690)) (.seq (.w4 14285389811483630 70375187350482 5277829764939958 4152861944776570) (.w4 375847049885848526 121956835578685974 308429820182079914 193591873670947802))) (.seq (.seq (.w4 45810741870406138 66790638414964946 374577934257161946 118712211126157774) (.w4 41447858491425366 57350532947706358 378523342922122838 11612223665809766)) (.seq (.w4 269310815432154726 255658446065182298 253827797745998958 246652303432420646) (.seq (.w4 45810741982206822 96061288277410682 94790256880428783 102530750181346054) (.w4 253546468798957438 6262978569411822 96335483055439890 118856431957508682)))))) (.seq (.seq (.seq (.seq (.w4 17564460110515594 315465513583839417 375000146843208190 66783204683091414) (.w4 71709394833448014 109566357431845362 74523448679009518 59181937154525390)) (.seq (.w4 104782266371874278 274089997654761898 107886754828459622 58059898509134646) (.w4 96064036829857390 256220412481969390 322931579688524838 22590611181738854))) (.seq (.seq (.w4 368240594024858902 173459850211665647 116330699222094486 124626076130674314) (.w4 57077244428355134 186271746193424918 58057978485473286 304777096405649006)) (.seq (.w4 102530187514290922 258327407298022178 308433943352908898 193591946687620058) (.seq (.w4 280184251020543254 145874683733680225 52850678625539246 336866730044493070) (.w4 123356410983816806 256220399627478618 246790713062002058 352425981422055))))) (.seq (.seq (.seq (.w4 173460223575917378 365857879434793622 186133808856894898 57915248445953198) (.w4 115486059566140894 278028722978360230 255660885705957146 308429820182076454)) (.seq (.w4 73541245623018458 31317791316050562 116885351057106671 90567174653151818) (.w4 14011903618257742 44826339855368622 20623163893680638 45389323945322462))) (.seq (.seq (.w4 211129874842298 5840801281802242 5283404802228386 36243715088909938) (.w4 253403523810132086 31324792304114710 121956835578685974 246790644269263274)) (.seq (.w4 22590611353572734 50993725067298070 74103581188883182 218782681471456942) (.seq (.w4 216108737911396066 214279223575123746 211886763580659558 163607761931540346) (.w4 209494179008808106 42051610523670302 0 0))))))))
def a2 : List (Nat × Nat) := [(1733,12756450136182569679902765974088651162469564613577032803270662),(196,1569465521136747004034387037989389526763930564531006799930),(1967,12756542097893398233103372122342875731392744626890644818092049),(289,190085644694247805405937991936955697501225669684871173),(2407,7285819913614459701613356203523963161565723535896975520311811934228881029750921936992),(2117,21468314431617345991707070250033462754860428640286),(2603,125131755285837715491471390),(1039,7012989922999361494363658974846988187352051772425199200981940365873659909),(710,23112470322496813958439379591779136756062939201594),(2670,42041602290094339302234211066752262283),(2693,104501592804628678015203530988868781643314743137251893523930816518),(298,1069593914283566959995175709487970972839026590530995887575945841331564226563725557850687879111369858236422)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 214420072571410101 218642326233356262 85219407586165931 14006590743316138) (.w4 124485910043102094 263819167373001898 224553485433641118 227931301122349326)) (.seq (.w4 203724543321905506 202176486759930286 200487701322865134 198658156921952790) (.w4 197391566770084414 196825107688397422 20618203145771654 118717756040484298))) (.seq (.seq (.w4 240597571970209214 307587748981443354 88596587753971702 34551356199995098) (.w4 5701158960563634 211121420835538 57359707253702658 241727041025410646)) (.seq (.w4 268324218760272538 274657581819829710 95922195735454954 258327407328562018) (.w4 118437397645298994 308432414342321638 228213304396421918 246790365107395426)))) (.seq (.seq (.seq (.w4 194575532862018942 73543075229930898 251149821141516930 67349788343737022) (.w4 255655078667819098 379084102482078122 340982846303316474 336015862383320753)) (.seq (.w4 52012373929689622 193594270208698238 361177452610653626 108581371353958670) (.w4 254666940044610910 365716755250879538 323488705523943902 259030351703509254))) (.seq (.seq (.w4 80997948638439598 93382010134530058 313776044966742226 256075487479930590) (.w4 73545192704515186 67345647809659522 368251091050107842 378102483421699054)) (.seq (.w4 366694392868283867 99997015813065502 122796587563027642 100981203121014826) (.seq (.w4 108581370024921566 277608370182883458 340517177103026414 79449161962817602) (.w4 278036483930916490 186271746015300382 256216409388287602 90426080689462318)))))) (.seq (.seq (.seq (.seq (.w4 330495280165229506 60026503823428526 93382182152111770 73537770843736658) (.w4 93664013381445391 121108210146151310 163617309584200874 287887060107077390)) (.seq (.w4 34551545209883094 300826387802428054 56650569295267422 268608923327071686) (.w4 332498000884342222 100278589430113002 256220412484455842 308429820181810570))) (.seq (.seq (.w4 73542804693787610 251149821141516930 31460199669762570 15735216366102754) (.w4 99186800131645105 329114618696637853 167416457531163158 124765370748701442)) (.seq (.w4 244679582017200702 123645560816866686 340385037280451554 80434075276610574) (.w4 88886115655944778 323490801483451190 116744218451971182 59463386360908230)))) (.seq (.seq (.seq (.w4 175992708336132822 90432308408812414 256079661981307842 322929913354329202) (.w4 123638572930897278 378102831195302114 9359894770460882 74103581187965766)) (.seq (.w4 218501197904811694 215967996127942366 214138481791670046 211605280013883234) (.w4 210476614023976826 205834892662871870 215123790237341362 363601965010196478))) (.seq (.seq (.w4 85219145813759667 98871278964122974 71426476565924438 163607757726222862) (.w4 263537679511000754 224271997571766422 227649817555310850 231027607472642394)) (.seq (.w4 234827644216220098 237923959156972070 241020286983412354 242145035840591514) (.seq (.w4 242707942845257326 243130095181305402 243270789750265358 117588918368277994) (.w4 196264111937754586 223992240557458642 9923876540323254 216215128310574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 232857551143379302 268606204682902170 274376110902025678 314488301123086726) (.w4 67486685926066854 222861534640410018 253826079755803746 244679582003697302)) (.seq (.w4 235250526708635990 194575532862020454 73543075229930898 240879875804431638) (.w4 52706707143205850 31324633156355182 374056155904678894 312200772268139465))) (.seq (.seq (.w4 21885682582231954 211121297104646 123645560827348574 54825778328869858) (.w4 332500457582822302 251569263575762498 365820625961422266 186271174811388726)) (.seq (.w4 358818934648538330 278028722978360530 253823782076098950 45815960487922982) (.w4 16959823089962426 117026061962937818 90566753538869250 14003846259215730)))) (.seq (.seq (.seq (.w4 220612711188861482 223146067599498562 227086846126004454 203583767177926982) (.w4 202035714911705482 200206196281252290 198658131152148990 197391532410346022)) (.seq (.w4 196265692631997018 240034858236058246 236938904154740150 16116325843671262) (.w4 241154560331940978 497690308183350 300827384459362310 118720470289417822))) (.seq (.seq (.w4 239612680173454910 268464956296069718 377677419000831610 102530187579958506) (.w4 121956917186725758 253826079755802814 244398102732019350 256079387205245738)) (.seq (.w4 256218505508231710 194012557081384362 123639281600502822 322929844509678562) (.seq (.w4 52706706961799450 57919160941481438 323174396840582242 18788457136462738) (.w4 365852209883972106 349523367288311030 186269147658526430 52717603380987502)))))) (.seq (.seq (.seq (.seq (.w4 340940265684271586 379084102254274786 255660868220552470 118438342774033802) (.w4 193591882261013466 163865190454340090 22307577107786082 81137706078408034)) (.seq (.w4 368666165203241330 122937282148499810 302243490900290014 93101041933822306) (.w4 72130181187569322 315612173750970542 244398102683258162 90425255758858282))) (.seq (.seq (.w4 322932228106561222 41587938551989786 344740285389413370 265931604112776038) (.w4 255650607686816930 121388735126284382 244391209345682778 368637072024476458)) (.seq (.w4 81139622522192990 280000903213295614 99154678317384210 88034823334078334) (.w4 260583944453163614 56652218555640286 124774342925157246 90425256002657122)))) (.seq (.seq (.seq (.w4 349241308027881338 253546331552681378 57210371035702234 494103813881866) (.w4 246792598486582434 255655366519496074 59182795338000478 167691562862583474)) (.seq (.w4 90427514928564806 376551634077190010 88033096465452266 120260816414804414) (.w4 56369167628175782 195173151615552010 93382817535041245 253827862404082054))) (.seq (.seq (.w4 372781134662535210 374047411277597093 103796498343994517 93382525513960010) (.w4 278036483930916490 372752461465201030 194575532652696466 187817766749407710)) (.seq (.w4 322929913243314654 73542864823458590 90435056913678454 40325037938771834) (.seq (.w4 353589645354138 378100675122103454 187397637497232230 377152380817710178) (.w4 98025862151478465 93241427211388554 92396787630380459 347177598))))))))
def a3 : List (Nat × Nat) := [(711,42041399451138487882965569566633574430),(1972,54284002622905816366447787299252590945443507223460290467310266060725985607710),(2499,55641162054877704109732775664706656333684708065221592770236828214562684141622),(704,133595527308750922611679371),(2290,345756795018041543306717708116003069009925),(2693,12756542090408774171777774778914646196693325187649303457439750),(2422,392143728046816343801526736359900499315669571347955717),(1382,4939963552660004321418307584585801730245148796),(2657,8965451513505319241690802287632442),(2679,7012983179309204523422083693451781944602644001993903833268933058499846149),(1386,74607830146358424278317553066842406942),(2648,2746423593921576662929418021596287155977109395644283740177)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173716621409462625 340518057567395574 14004138176352818 178252698445874558) (.w4 353589641675370 41306455002514590 251991746358478218 347242968201501542)) (.seq (.w4 173745546850534898 92679340573657558 31460208381725046 57783259667046030) (.w4 178251556160084774 71113959735306 41728680351696022 124910239894150138))) (.seq (.seq (.w4 84658900565469278 50600506798055170 120551629557137806 92678460175617394) (.w4 187815954261943758 377109912013315726 58476909618201246 349240088091230222)) (.seq (.w4 40322559615108258 256081921258098082 308429820182076454 246790652859196378) (.w4 266072337250977834 367682359875928182 255655087236254218 377152380820335018)))) (.seq (.seq (.seq (.w4 93522464101959893 84945809802075278 167696536601826194 257200935280286818) (.w4 60026959095597246 372746083412149906 22312009470119194 49330213071330402)) (.seq (.w4 275213702548886742 163890688615450754 120542339549565598 275250102435912802) (.w4 104781244131386545 316168573691300606 326722691289386430 31460208421573170))) (.seq (.seq (.w4 267617451613686230 302244010591329714 19211979326299790 37084343214342146) (.w4 248761888036684838 122796518849716970 121956852886346926 244259766130383910)) (.seq (.w4 246790712989129506 4159871421712426 90431638249473322 363596888271554426) (.seq (.w4 301952283431313039 33852483728638586 366420906707979010 59464275399609554) (.w4 124765370673733342 322931579688524910 246790712989129506 266072337250977834)))))) (.seq (.seq (.seq (.seq (.w4 90431638249473322 275258439014090618 78613309788071961 120402804702514190) (.w4 116744218413697262 59463386386204882 313782921471658570 88878779947359966)) (.seq (.w4 256220412353383222 67345647763004462 88596587576467359 255650328505943770) (.w4 86205347367519647 65234654155311478 60027405761447958 104078076418657206))) (.seq (.seq (.w4 302244010591326878 37506555696973214 122796518849715102 308433951940353198) (.w4 246790712988867358 4159871421712426 90431638249473322 18754815776458618)) (.seq (.w4 167697932553356882 302236442994215682 349532927606728574 187674984944312030) (.seq (.w4 52010900872169066 377109873442100442 118858248576370554 378100675123813486) (.w4 244679581943931866 187394210095373154 185845272863776138 363606522117561442))))) (.seq (.seq (.seq (.w4 24989496291142111 57210220713290218 327285654101623602 37366320702357514) (.w4 329687949811581994 258327407542737822 296748694354854006 266071748895776134)) (.seq (.w4 31324633156354210 353588868261982 251991703447078466 377571616750773402) (.w4 187675186671978053 336856318802198538 187399780683160478 354983530225146978))) (.seq (.seq (.w4 50638113380042602 33847643011490273 90566756958045306 273813148208270658) (.w4 305197273196210622 246649906667002990 11614543151302698 345440167366427526)) (.seq (.w4 275258439137039566 50600244538057093 244679581952843406 16969409344111126) (.seq (.w4 246791301448149482 46514695779457890 363604713824916686 40331252924849807) (.w4 336866343391007390 275217890222213942 104922007437125590 278028722934844662))))))) (.seq (.seq (.seq (.seq (.seq (.w4 256082243497561530 73543083875310706 296745949940352298 308434007713324422) (.w4 266070129692973926 115055926012520542 65270757676616914 75649859656164481)) (.seq (.w4 59463914659450018 57778466388903742 163928991167614426 283939246658487481) (.w4 163894536877837326 45671060929970578 167692396028429510 327285654088515594))) (.seq (.seq (.w4 37366321036329550 274657577524855850 248763571933617390 100278589426181290) (.w4 256079743589353342 253827797745998962 31317791316705398 255655366594076914)) (.seq (.w4 193591942392783422 163935085726211466 314206722812349341 96055683102745354) (.w4 253546400203218158 89861218393758766 112280794068749690 9078768470271493)))) (.seq (.seq (.seq (.w4 278028722934842782 32310212342784738 634995902579026 251991742102044682) (.w4 46521198225728666 73546004333137090 296748694612286510 246792598426426758)) (.seq (.w4 255655319349566306 56929183015872606 9078768739754082 340553345047659350) (.w4 167699435580106753 101121923402638226 263119126289778078 70020102414476646))) (.seq (.seq (.w4 278036483930916490 187683892639891938 253823782076483178 31316335507088346) (.w4 265934992888637650 246794724547957966 255655319349566306 342530958449125802)) (.seq (.w4 58478142297278069 40322559576966746 266071753267944442 58337463893462494) (.seq (.w4 40331248295544194 263109415567040874 104930962650108574 278037858320452854) (.w4 187817259924131258 124909522730296838 121246302124711566 266064348480612830)))))) (.seq (.seq (.seq (.seq (.w4 379082096563920262 256079662213040170 322931579688528298 378097170423946082) (.w4 186699515364616286 360193926684939446 60026198870527446 249183323118964058)) (.seq (.w4 246935230088808398 88736865737187282 145875375239923214 121958334760943618) (.w4 185992019294755886 186268121153209622 275258439137041806 122240488320733737))) (.seq (.seq (.w4 167415937606027734 299420477539944010 175993468332738126 55099686616367118) (.w4 249036645992695310 43419102496496554 314486295320009690 95915654460937390)) (.seq (.w4 258327407328562018 253542307099909230 266488678621979198 45810741975129498) (.seq (.w4 177964609251382434 255661156315372942 275258881623009706 72130950273113281) (.w4 88736865723130175 339786217844445234 16536738662130982 115478624718623382))))) (.seq (.seq (.seq (.w4 52010986710567366 121952841497775546 243415341200251950 266210630749459622) (.w4 376551840039935074 163894489688509238 58900767141340942 256075487418720574)) (.seq (.w4 90426080689462318 379084548981458810 367688141096692190 276909479344712186) (.w4 185844542826159758 378102771184508302 275258563802504290 248051543475291261))) (.seq (.seq (.w4 301680081501488602 45818185228163846 3307426797945722 284229122382433578) (.w4 55521457013859886 40469550841011194 95924068292434846 255653274811698018)) (.seq (.w4 243414898641669514 22596503944764814 100980906713220374 116604205935470686) (.seq (.w4 315606757855660730 256079662113295018 55563869737913738 358812041294325917) (.w4 61716702262795998 314149686 0 0))))))))
def a4 : List (Nat × Nat) := [(2648,335256786367379963736501223334553047623824009809223697),(2023,12706337547716898212198742163531032182223846198145475888496670),(2417,470633786810262377469179045742238521691978450987532135600938085479136163249831941),(2682,345748155015774149024547458830160240066565),(359,560825222089629909838615404564328114356252),(2168,23203769448100399557962794020845346836148262494237),(463,6110749953157773204031641182119691748524638330),(2232,12857061556635759414445318893558290832644049384696817065508960),(797,703208279958540835177608986629),(2419,20771662113441433414294216591689465885),(571,1557112010381937570161111736697228628857831139369766109189),(2693,1557195079395602315890841647816729271429993283022961647622),(2679,39881383643390441766613443135194652689),(2127,89395491599465613364372406612461240350),(2499,560822729401772030652488458187155763167260),(1955,190087289753408708600238060850581861554559538205802513),(1972,10547108719440590967129583139720616231845502539296075702555180912353722375),(2316,4472591603989541060792746570067237617741486703653742810452165705422909742919997124444372903010311),(394,191584050452308573441950473352044974976994007120437344),(2396,1705321951745568317098931883608194865981333941477041357078808541356128)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 337320321514677617 114211459279948945 70300503645685386 66788685029509510) (.w4 121386979343012674 287465904535178538 122240801681637838 252561121817331014)) (.seq (.w4 377108344455764986 185845251406107814 255655327720869238 322929904651282118) (.w4 299138865242473283 248053386169755806 278037858495039130 123645539315156442))) (.seq (.seq (.w4 100989097512207170 124906288348468398 41026461820460754 37226330577764530) (.w4 34551162930529162 22166160859004950 31314720391889522 22589765149199734)) (.seq (.w4 265227933794374818 379083853278944618 255660868550723626 118438342774033802) (.w4 377151139574784574 178956407417408257 59465112932785250 365823486412136158)))) (.seq (.seq (.seq (.w4 43423285555694390 379080125297141718 35263766939767474 35396738934047258) (.w4 70375295356114 278027082197567130 244394421689319574 193588162914884382)) (.seq (.w4 266205086268851206 187251917641817482 377114559161242802 375284314850004274) (.w4 322933705748192302 152500306557577695 367688196835315942 377152823199341666))) (.seq (.seq (.w4 309554311211846413 366976709706844142 102670967838812678 59190732428119458) (.w4 178810176659066034 366976812723937514 100286664216743354 256220399599814526)) (.seq (.w4 308429820182072714 73538307693808286 8100936802473342 38210483646441374) (.seq (.w4 12314888861581318 64391676574114418 31457004211473722 248340551998573950) (.w4 244251309073574086 72416969213680422 144474936775476890 64387781157617895)))))) (.seq (.seq (.seq (.seq (.w4 11613018353369406 378513477192319870 122934443087569366 61721946455870786) (.w4 308429820059259502 193591877966038294 72412390605786554 256079765041251994)) (.seq (.w4 363603103108635694 251991957112520935 352438612590614 44262874566566866) (.w4 22597779309399390 193591946685782818 8135391895162298 178810567494672617))) (.seq (.seq (.w4 366699525611389158 97040708270892946 98306950295522214 255658128251620070) (.w4 118438342660660334 95639410729618830 102670241966262002 109678169330231530)) (.seq (.w4 327990935235659434 178528263557949622 178562597716696306 296474709851837401) (.w4 98166212849240074 277894075761231470 271419992505264362 102673445963892466)))) (.seq (.seq (.seq (.w4 255652566118369322 261845655789545707 71434285001672710 309133563335222938) (.w4 71827166535666 122795518120239574 118438342660656522 62560732117934654)) (.seq (.w4 123639281627630286 309176173840899478 178810567494672617 262134221567764902) (.w4 97040708270893238 98306950295522214 253542307099380454 122099183679380526))) (.seq (.seq (.w4 73538307693808286 347946737188277094 104782352279471762 124906288570504154) (.w4 259030407770089650 256220412587089626 22596649961852298 73538471010576578)) (.seq (.w4 62560732242315982 257621778792229099 347694170779491602 366693877679596650) (.seq (.w4 368526557213689722 256079662036887746 118438342660656522 97321882399743522) (.w4 143176457570682922 118011202724406518 144190030112819574 121390479907956114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 79730194555799610 96338455173469134 44826773685870370 16264012854136810) (.w4 61153391484669274 325737558970010206 17663819676845722 495577064211246)) (.seq (.w4 54537230628093958 11611326015276366 57070801776483522 243968438461865446) (.w4 345448963755944454 253823782076488802 271415972464626982 22591500128160462))) (.seq (.seq (.w4 367117511532807446 95642344282727514 246653956765854122 144091542313704294) (.w4 99574739019309689 104782266328745634 122795518120239338 97321882399739278)) (.seq (.w4 6825971224644454 8384117619100986 11751582425350342 374723529465725258) (.w4 188802353680023906 122937277854059934 104928845186796426 109712777151710874)))) (.seq (.seq (.seq (.w4 144048631169091186 255655555552451366 122099183805471854 102670241966267938) (.w4 368531105841745338 62569266193311954 144091100102994426 82402609102393917)) (.seq (.w4 174166325048576498 10625880243503906 7955363913993526 141511924653039826) (.w4 146724593317513974 296472343327607606 59463386371655986 52854831856159454))) (.seq (.seq (.w4 58061805561646126 277612218532431470 41026461820460026 41447381482143990) (.w4 28640794022052898 22166160859004950 266627800921997938 264805669863497110)) (.seq (.w4 255653274831494510 308433951817800814 102670241966267938 31317791316050562) (.seq (.w4 368531105841745338 62569266193311954 327472047429986810 40885986309113405) (.w4 32018777426923519 253124101734858762 248479622984834022 368522069193595790)))))) (.seq (.seq (.seq (.seq (.w4 375280234631070998 377109233340459514 257621778792229099 347694170779491602) (.w4 366693877679596650 121956848437102458 271415860744625190 73538307693808286)) (.seq (.w4 124631912100105062 100282906062949826 95634849508822434 246790712856873678) (.w4 187786440576275838 122937278004003670 291652566602813498 117591903182718046))) (.seq (.seq (.w4 146156158966374634 262135123701335518 104922759238061506 98167398217877154) (.w4 70723306200258 253542307099780698 122099183679380526 97321882399743522)) (.seq (.w4 123643602364729386 255655370916565962 350198923614165858 28087284411073074) (.seq (.w4 28499721502262298 12033057533526030 187682746040126198 52285740036066626) (.w4 146163881208514242 310541019804015770 97047545838898058 98166212808477606))))) (.seq (.seq (.seq (.w4 290556356595227842 256075487342697314 122093385599618442 97321882399743522) (.w4 178244984727865386 304950754876661966 280421586692933325 29907633407198622)) (.seq (.w4 31737967972656174 304770619478709466 121952781081709614 62560732291468582) (.w4 123645685502773290 6544629336877150 176282687220810082 78745358643307534))) (.seq (.seq (.w4 16255809273924962 340514728905999166 334755310886132618 60870559322017090) (.w4 122937277957346522 73544750196788618 61152863228597454 259030343113050122)) (.seq (.w4 146161604937325678 334612962052250722 52284893920297422 117588055038956190) (.seq (.w4 146167076765371058 356421471222703806 104922750449295994 98167398217877154) (.w4 341679298 0 0 0))))))))
def a5 : List (Nat × Nat) := [(2396,12857061558880625762106854761135970920966400311297320435146848),(2679,345766765810201302156634310183131675869201),(2607,31583440765465868043746374881923677948097413330359399455746227919218647582260200858501125),(1268,12756560491581058806083253302186433784045099980372049433935902),(2196,54736481147109155912058822676168211909055029506571069599527412730503880753159),(1974,105621676612726624001443755156649913787119202144027377532651004437615427698695),(1267,6004088469477248869474116007329797),(779,42540062788513380080391850595911295072),(1023,47867011119419129755282253146415255674281259417630),(2618,190087289965265787986278980695171812442108268143427601),(2099,329432381815899344498772702872685662789662),(1733,104500839515641288017561270956106340548636643141819723654057148422),(2064,856077048757802749271463335996791472607833856296223764722061286817798),(2166,856077048757802749271463335996791472607831375882082966496156277940230),(359,12053476046135836234678747109166956787696823396128393827672068),(2606,6805430988440899087761093646996680718342490104868246400088764638696317225723667916711462063106977798768852354537905977976699791468489691960718464407986692474093572)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121956848400017593 308429820182076454 62560732256996750 187395098992249550) (.w4 295483796407258554 11023904607900882 304774639568093514 363604713823214902)) (.seq (.w4 6547027116991783 12177471392516286 55240119162569290 16265180736459422) (.w4 248060215226081378 98731662387520806 57773656056599766 262129303752345038))) (.seq (.seq (.w4 100987009968704962 103944112327691686 104922759224959002 98166212825515722) (.w4 366836075283815618 243413571633487254 295483796407263706 187397689130945978)) (.seq (.w4 97322217413748970 121956848590989522 122099183679380526 62569266193309218) (.w4 372156351380400634 95638942666792090 307979996293826290 40754942573872622)))) (.seq (.seq (.seq (.w4 141241505205920742 47791563650435106 333055268476354794 122802896887554518) (.w4 122099183679376778 186693971456493298 244398102507489802 178105643123415846)) (.seq (.w4 47614620888669282 187110497252083026 121388796228739014 261846407165716890) (.w4 366702119558121506 62561539745320230 67345647868384438 77057548231056162))) (.seq (.seq (.w4 366737806465897414 19493789257893413 44273148109980766 107036570169312102) (.w4 257771900714689318 313497211496111250 97040708306674274 59744930052115434)) (.seq (.w4 259030343149225626 253827797870912762 95639406469123366 186693971456493298) (.seq (.w4 123645414975014778 333098252538939534 116322530176212161 87752510546445978) (.w4 187113203140733318 256082024218953326 186553242636852270 255655082941286922)))))) (.seq (.seq (.seq (.seq (.w4 57914827493647611 114639963716521306 347138457627860114 109432848544764570) (.w4 105906774668020422 333064206410261078 253827879464409898 62560732257127822)) (.seq (.w4 178105346829259966 2755686760815714 5701326695113086 366550790680422866) (.w4 118856556563079638 123638573149658210 373985878586886286 146026592578243038))) (.seq (.seq (.w4 59463412125738686 253542306952710890 122099183679380526 90429533716155038) (.w4 178105643123410810 100700723701980258 366552555974756830 304071248593363542)) (.seq (.w4 271419992505256078 45810741975782590 178105346739737782 31605780924963938) (.w4 187110686243357542 2748184323236050 167551633107526234 109432848606896266)))) (.seq (.seq (.seq (.w4 105906774668019722 304072283809063510 90425891720336766 121956852758549446) (.w4 95639410590555182 45810741975910130 378206980934800566 378270910325531222)) (.seq (.w4 120271615124639797 21894620160655490 211121281369242 56507967791105630) (.w4 263111730269193882 47649572272413890 269301538344863054 78497220206050))) (.seq (.seq (.w4 121956848674611202 122099183679380526 186830924993732130 186548938847884474) (.w4 246790712790424674 336126240088855934 365850633746320762 99431608956030186)) (.seq (.w4 114358510132854786 122802896843508526 123643580883345982 363603103148346362) (.seq (.w4 146018238800372163 16265438784327034 295662080644815658 78604320449439769) (.w4 76915784274611426 124632067673491162 211679663818302 329826496860979202))))))) (.seq (.seq (.seq (.seq (.seq (.w4 308434024963711446 246646221500650682 79452022436076390 74382758390861046) (.w4 256079765040989834 363603103148088366 146023148109736115 250302196767334610)) (.seq (.w4 16265043557416962 121251043779480870 187113783090676602 279189605516385378) (.w4 38495459244188457 78359854121938 15841916118834314 361212923713102494))) (.seq (.seq (.w4 78604320481415726 76915784274610026 279157921368842018 52856180635147750) (.w4 97040768452598674 58901063442697462 259030343148832410 187116196732936642)) (.seq (.w4 325459253659108978 256220412424166246 308429820182072714 62560732256996750) (.w4 45810741975782590 123648047798359222 118571830275777571 255658205376483994)))) (.seq (.seq (.seq (.w4 317719876424273190 167550413242801919 16255263924587623 146026330647628902) (.w4 366589587246620706 167551074760855605 120267942729681586 61153391740397746)) (.seq (.w4 259030343113050322 187114221061868538 246503478277643166 277612403334650878) (.w4 48626561030626298 31878177169933454 633342319985178 22026093404946438))) (.seq (.seq (.w4 266494571035558502 123647815878778226 308433951817800814 186830924993732130) (.w4 186548938847884474 363605465235266658 29485210591732771 163750501093806918)) (.seq (.w4 90569029949260174 4859096284473378 56226376797585582 269312602388504018) (.seq (.w4 246649979872543318 121952660987255586 122794414458344634 186734558807264606) (.w4 284230045762781273 289567384441782434 193592500756880794 120262539701327034)))))) (.seq (.seq (.seq (.seq (.w4 122238357929002690 309421961802091718 77760801760944266 70018766710441994) (.w4 67486857684650194 325464382039073366 22589765203070326 118864055461942454)) (.seq (.w4 121956852885956818 271556709776038958 378093171929057950 117026165037050334) (.w4 280422742025111238 186867814492341978 186834154747929937 117586173844455958))) (.seq (.seq (.w4 67486685932757462 62560732291468706 187253472467820230 186593821350239330) (.w4 248332898342208577 38492942432279406 10907509682406354 189084459999626070)) (.seq (.w4 61723269477239474 122099183679376778 187254198484798110 61157901423676858) (.seq (.w4 259030343113050814 188666349366615150 333101546851078222 9087487230158317) (.w4 41315268264008698 288160009555608162 29777444219847206 146869733295718862))))) (.seq (.seq (.seq (.w4 22596826106371170 363602832619015610 119416130394300415 257620563049119762) (.w4 29775026485661094 288165146452230606 262132404798825722 97047975398280642)) (.seq (.w4 98166212808477606 244538852991769794 118438342663019298 62560732256996750) (.w4 73538307656586482 186590527169563494 313220525483828969 18788950792013034))) (.seq (.seq (.w4 117586173825193214 109714173098659294 121952781081709346 277184392517853758) (.w4 255655362119928526 313257560935173562 71608106164265 122935113102729314)) (.seq (.w4 96340581179006262 61723269477243742 118434318197008674 277185401859809854) (.seq (.w4 266490207503977166 98166212841637578 253828343331757250 363603103110862066) (.w4 348115850356760439 269845074 0 0))))))))
def a6 : List (Nat × Nat) := [(2377,1483618830074881231602163529344605201776687546713359228954),(2687,3855428274167074659209300110658734789700451860801491888540958897582551722543804456966),(2160,105324093993099612439644617615091723906229193023851937347731177477),(793,4772703877291493473181143043776453079592402988),(2618,2832521343356788178622724100405859009907900433),(1327,4766911013347134811801740488327307),(1325,12756511427028666420486252372161457668072981310866043051319301),(2225,12756511436008315301802739180888352199848237932057656929148932),(2013,57450247810664325357688806811691235117764935973742881470137577072813609828359),(2058,15895101598191741266095561036960582388052681572366)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283375428899905577 123927358198452302 59746025476007826 259030343149225626) (.w4 264946415943099078 295483818026669438 22599570398842298 277188219420349642)) (.seq (.w4 255660868257786090 118438342660660334 95639406295589438 368567750512945630) (.w4 121950917103651505 44262874548180191 153055607372420339 356419568440775922))) (.seq (.seq (.w4 18790806300329666 152633553764155394 61294726084371006 150099578665896650) (.w4 99432833056707806 100277528586822238 363603103063149262 359378934051670807)) (.seq (.w4 325607043541307646 150099578720820274 58900767122855134 73403143881238) (.w4 114773490064368222 308429953377700642 152351301256678046 363601209008659554)))) (.seq (.seq (.seq (.w4 87189350225185559 356035267632497534 356004275306047845 152633532328779026) (.w4 246790712876404994 92678219645233031 103383167905235838 119426623103896446)) (.seq (.w4 152633532292735586 193586766842496278 97041184779995742 153053786106038742) (.w4 101124234180371442 59464541759935710 271420061227485926 95634093449616430))) (.seq (.seq (.w4 150775899832258794 121527781201348866 367262054615425638 273531076395601366) (.w4 57915909893597062 88598919769950394 150098414975650814 95634849508826226)) (.seq (.w4 153194154228781290 246647054766902714 88033723655592806 98166212841638890) (.seq (.w4 259030334522591298 152778289836006510 39345517940808802 70388340556122) (.w4 188659537313202726 308429850073042898 53938234382553330 288865384967504990)))))) (.seq (.seq (.seq (.seq (.w4 18789049548472342 61576999985546086 57914827243456194 152639218652483034) (.w4 376508338649635938 255654318483901238 52144439929250347 70392635524646)) (.seq (.w4 188659537313202730 363596651987144154 142499415203555207 19351776400058246) (.w4 61154001438974506 259030343113050054 253827875122121494 152351249827701310))) (.seq (.seq (.w4 22593029210706162 255654254021643706 310404878010583831 97322891721377670) (.w4 61583617569819646 307733966656964654 99432833031802090 100278963062121054)) (.seq (.w4 122099183805468042 123645685470269682 61574702066730887 142499792962390490) (.seq (.w4 70020463418747302 67773005621823130 121956848493464342 122101309865139246) (.w4 152634455774666274 152489758117531906 367688141096691946 326585689402215866))))) (.seq (.seq (.seq (.w4 104782236320335918 114357793104922258 153052372958383098 304770842870874114) (.w4 122802896874056190 95640535994666378 97324635526729970 153193711820148970)) (.seq (.w4 39945358549130338 4585399521185745 150106472052364510 44262479144747630) (.w4 57351980351422478 45248560691611222 268887190206873930 345448963750690818))) (.seq (.seq (.w4 308429927373800910 152490466665894130 246647123443781050 98166212841642854) (.w4 152778289821719746 70941390642274 16259528829774262 323776245040219862)) (.seq (.w4 96768231103990778 39906982927468186 256077768017910630 122099183805468042) (.seq (.w4 152775201590812194 45810741943798478 153193711820148974 16263951339199586) (.w4 323776245040221482 259030343113050814 248758181559340026 251998944952780398))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41448442348897894 774633888744482 22026093385154578 266494571035558502) (.w4 31315309029039474 121956848468036374 95639406469127214 152634455775586782)) (.seq (.w4 152490466665894134 375284314850791682 40711367198451922 40786218721287570) (.w4 150660411190216197 149676752238610490 363183806934230094 13168891679549430))) (.seq (.seq (.w4 634987298096474 57352280999133198 332500504901125718 308429927500153990) (.w4 22591336993066382 100284898758165782 79450961731460942 98871317587889062)) (.seq (.w4 152778504429962890 153053786218372210 332531175194169602 50314388785529213) (.w4 56650633712706638 24704027006534986 49752435165824346 355526730908802)))) (.seq (.seq (.seq (.w4 87332213582004238 31456492998559258 249046228028427646 250875991396129706) (.w4 243413618879439486 57917150885258474 150944454654495762 152633532292730250)) (.seq (.w4 153197409714504322 124626823463897542 105906774703934214 309278449791081718) (.w4 152351391423203998 271420533695257698 56938228040181854 20759687920550498))) (.seq (.seq (.w4 119699482276728786 117596052190073002 152633506264845510 254533104369339862) (.w4 347132638069857350 97041837665624202 59464790821112510 122802896874048450)) (.seq (.w4 45813100001565942 153197418352411266 95642369851199726 378102771084238374) (.seq (.w4 375284314746195338 365011370486638802 47897070538261514 36249973067677702) (.w4 2614781810681950 377143052151362626 44124468993528449 274766009202445758)))))) (.seq (.seq (.seq (.seq (.w4 378102771001400154 122801355140046354 368497468728346222 368557644267982014) (.w4 157845208535083249 270860835003634050 378127844964893314 145459712899098145)) (.seq (.w4 378098948481684558 107316108251965674 258754095111407258 338942566108962334) (.w4 5705483952917834 70487198597194 246362083889718818 45810742054161714))) (.seq (.seq (.w4 100419227109271646 177405194034810046 99259777018826146 158402106982599462) (.w4 99891561358233954 67627865794087685 99857901750654082 102531007740973302)) (.seq (.w4 246372232942620919 251855342661996582 152782052015811066 59464631912172986) (.seq (.w4 369091959760160406 152816824282455570 36251055437054097 157701924262445174) (.w4 118864347580663014 277018100979801618 4152857903179922 251855342661996582))))) (.seq (.seq (.seq (.w4 270857609359731194 59464790749290050 271279405353207446 325314860378064150) (.w4 36251055453972786 182470583915324350 22596632656285934 368772058872481046)) (.seq (.w4 157701172755628150 22596632687614954 89307399390201110 365433343490462346) (.w4 177686716197045250 251855342661996582 119701045981810926 261709367835172522))) (.seq (.seq (.w4 109146584520006870 272546420708279574 58902386256711098 102530599701644934) (.w4 118861074924380650 269443731840370410 368770735936576698 265931603886933274)) (.seq (.w4 22596825989846130 4162989713297655 184300562272951130 152771941723214918) (.seq (.w4 363603566945701282 182471761075932191 266213044748230042 122798120819690526) (.w4 109177796049051154 4153175736002081 128427066489904526 113479418))))))))
def a7 : List (Nat × Nat) := [(1335,1138975868651956466239403303051),(1340,90674048666048764682936325),(137,18270855801396561596825689725971265666028197363717),(86,162092494581381171871336811514107725689476958284665711696929865733),(2186,84410744655733998319903221833609576478),(2529,21104030016570480963547687589379284997),(2205,581899828622088314213807530123),(289,856077871459895261617826389511561567331853662590473139238867118047237),(2666,42207857122373404780085109017207357457),(2593,179607956757364799835022047592395476190067370083057675),(2618,44761141751839343674320203433867081939731293356076),(1085,2832475066782940538269404925143131782738468881),(775,104501592865938228409820636374579189135966341074127272619249360913),(865,345761116307151570774635649544849383899153)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 363599392235785957 37508016006794631 265931604114742266 183596879184468822) (.w4 259777315351630922 16818136321032781 246371455540854894 261747640246147922)) (.seq (.w4 157845208535083249 182439399471389674 122801887610218930 266214985995165355) (.w4 145425439904571050 246372237237627138 182893990625345654 31322520266937446))) (.seq (.seq (.w4 152771233053607190 121819632852081878 271279774767975866 17100237411428446) (.w4 45954498972164434 36388764674360242 344604392470682450 134900801871613318)) (.seq (.w4 258749976307371750 72411274185612778 59464455775913734 360924520949156798) (.w4 118861074833281270 64389416478287966 119700843767205786 5705221959918402)))) (.seq (.seq (.seq (.w4 294926752004768638 181767274596601138 2603761680056962 44132340869605470) (.w4 56928967989624906 16397366964323662 269310708213023982 371765654242794970)) (.seq (.w4 182326814345466798 181622839200907906 157566100085083578 299535906160712538) (.w4 20759060872889878 371759031364551134 3870360427762746 45815599556666914))) (.seq (.seq (.w4 246366516042339390 363599074463521618 371338094396090695 259316740413139278) (.w4 122092904568659142 260438495641280014 45815599556662310 193449220433581118)) (.seq (.w4 59465151674260314 58901510124144278 368109381933565574 157561152527073398) (.seq (.w4 372085831116854318 140536761245176885 119697266353965862 44121359661470778) (.w4 5701326423392330 328551669032878114 102678574226546878 118864162914901542)))))) (.seq (.seq (.seq (.seq (.w4 181766553019032470 36388159101142294 59464790897398814 364837134389937814) (.w4 371622747648624670 17099684311401338 4152771986137426 367963697709391246)) (.seq (.w4 181767274725313842 68189213696400210 98306946000291850 193451900514797218) (.w4 363599387996134234 374469039869175759 124908947225517985 114641488585099758))) (.seq (.seq (.w4 36381330251387262 59322666074182698 181207034777902570 354065896168689374) (.w4 31315699976045133 182187743464854446 319826060415019410 45815599556666914)) (.seq (.w4 251147158448571010 122799001414075606 89444232940988510 120261951471816730) (.seq (.w4 298301801840836690 21886150630645646 298715334095732910 348262506445079594) (.w4 346569812763680150 122098054245589450 371768454319646670 269443731840370898))))) (.seq (.seq (.seq (.w4 246087012468462970 181200914290383706 157561160993805358 320534292085281854) (.w4 363606754038713650 73123173411623159 133916528496676170 119567995405314142)) (.seq (.w4 352026603235590 193455001660359838 321938110876165666 181348373629436022) (.w4 133916528555003186 22589765062300718 379614570667250730 11610845223125102))) (.seq (.seq (.w4 121391360079888706 116182329359141166 107886436837827166 145032994781210378) (.w4 104506593967412278 124906288348471322 45815599556667902 97323699250987650)) (.seq (.w4 104923360358632294 99723379079578490 271701944040097434 133921136979282586) (.seq (.w4 121959412617385010 152778345587612782 378278280717478314 20628734413308521) (.w4 264946415942966682 356141623823641086 100277270837267218 271696635692654058))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181484713061852610 181908750774243710 181622418234606870 367688141000875106) (.w4 67629771909081182 376124646363039726 329265045601985338 45258448013306002)) (.seq (.w4 1337184400639314 72574529775922 4161580677922822 329968754572729742) (.w4 278452249763588202 340100754451008930 181484713061977394 181908750774243710))) (.seq (.seq (.w4 181622418234606870 367688141000875106 56929771424163934 43427950046020798) (.w4 36243676434204102 377815342221722570 330522023910247158 371768123862361450)) (.seq (.w4 118852845428606286 157566770117414622 8514859951302750 140526568954724366) (.w4 119699474017881402 248894679867137922 20903225754327982 14285510329966518)))) (.seq (.seq (.seq (.w4 157566770410225666 363595990550909998 73115854988944747 256501913304240154) (.w4 255651711436000006 100278589451213934 1618552118090875 371768961196427122)) (.seq (.w4 70375191937078 31324354262794854 284928605249409966 274651023214316306) (.w4 314337702111938198 104784963832978922 321938110634199806 59188229442044022))) (.seq (.seq (.w4 278452249763588202 250872237625385418 45810742118649274 181625815553217586) (.w4 256218136081011070 367680315570461794 145280935954164138 372326933516453918)) (.seq (.w4 368245236941527898 266210866194653758 321977783351319386 102529074988263285) (.seq (.w4 360932389365550018 183456884611426646 320537376045737410 266210866194652690) (.w4 36280664809610074 182896490277836157 321938110883632230 350200435604790802)))))) (.seq (.seq (.seq (.seq (.w4 119275195339178342 64818738105745410 65093276716699006 280843472691857418) (.w4 102679394566086842 370358983704381170 265081290614969378 372326933306613134)) (.seq (.w4 22595885450593290 182330958988907550 118862591020831782 253827797981931730) (.w4 181315449378251326 366949055539390690 308429820047855070 193588188419787422))) (.seq (.seq (.w4 356006915708258174 73117413860516526 8244342307489830 304772732602618494) (.w4 118434343872826146 181768030454620734 97321882399739278 244253684407538726)) (.seq (.w4 312413136005045030 269301199020687945 124915900699706974 71432137391147918) (.seq (.w4 122099183631803086 102670967783361182 193591946687614394 345441902754045955) (.w4 182186446103708502 254104475425246630 177259822545964354 45815599523504130))))) (.seq (.seq (.seq (.w4 193591942253581374 356419899110656934 262132404797115238 181484717208707706) (.w4 95634737610688202 67345539515128930 121527776938103726 288864053498291514)) (.seq (.w4 70375437435490 140526556074420634 288304397833937958 45810741971198526) (.w4 261844783767424442 310545267702173722 61155977164425926 368242556822292210))) (.seq (.seq (.w4 11797860935865406 16123429705945625 275927225489883150 65515304547980342) (.w4 330527345349298934 121528799124458382 71707930252871914 308428261164524130)) (.seq (.w4 102670967838807086 193591946687614394 80996634406880970 98870402795898522) (.seq (.w4 74664224777112538 312374760383514274 95636661756045506 271417789118350614) (.w4 255655199079079022 290026516714129643 0 0))))))))
def a8 : List (Nat × Nat) := [(865,5152242132286010876513676278751249),(1845,594273486063829020135794622528),(1859,15895101598191741022748739986159344252550769680390),(313,2676367115339112279340953270075760781662756875),(2643,280425904937285030711113575650667390165009),(2547,52926815550256836403179837654485055119075028475671823220141646239611939577873),(2660,4868092779429480697387979007975441),(2515,808892616450551575344941645653819995294123679054338786419042171363334),(2641,24848036940717982599364694218105495745317786755086),(2024,4868092779429480697383578746626059),(1085,345766765161087438022987895769378425389073),(2287,76774390522927207358120000),(257,72543150154276005246533696),(2416,345766765769589437600949985576461225148433),(2616,34231677848793304005157396244393746449),(2607,104501341720568991582030646262399497750782351787999870978726543366),(2219,104501341683780118952356893083949852621638928120621241860507287558),(2048,15129484067155386734755151710389227174026225816715125109058818692679319558),(83,225446880864430758676292700007396014393273606536190980584647016454),(570,7012983171904383792542520097902551670604868255435860828853017110053634054),(2060,5742784919169973286008112496117716479759327258)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 52284894169605721 316311256902207086 356702808752982706 121951484103820154) (.w4 193591942253581358 145033115260750526 97047975310467106 98166212808478094)) (.seq (.w4 181492194947308738 271417789118350614 62563365055569006 80333723375963430) (.w4 175434834800092485 335872784182742274 121387005057901834 11612339633202490))) (.seq (.seq (.w4 255655207597708334 350226676743832411 211121270358562 121396316732588374) (.w4 118434223667225866 286235963218402082 323073137279697237 121527441898540410)) (.seq (.w4 72102030027110 166573681757979482 67352455506107546 45810741915489198) (.w4 246790712930274150 118432505833525274 123643791596653214 368243364335133246)))) (.seq (.seq (.seq (.w4 345414433183437886 121387851357161042 323776056036365370 375000120874046686) (.w4 121246301856794078 266353915377427042 119699473802537370 289431070777477354)) (.seq (.w4 356427166349073690 88034861731744454 97884737829668554 246792718752221926) (.w4 253823687529012066 121956848640134438 122091169181144110 123641016789442082))) (.seq (.seq (.w4 181908742117861570 182330959162575518 375281175203224674 109679221893179602) (.w4 301644455879445982 22175429398562150 121529997342346718 67352455284202650)) (.seq (.w4 95634849264247358 123641016789436146 182159062664289642 356710612708565790) (.seq (.w4 177269515984113690 356427166397177114 104922750449289226 98306950295520970) (.w4 253547418113608422 256081272593652782 181768009036008842 123641016951573902)))))) (.seq (.seq (.seq (.seq (.w4 181908742117861570 88286423333936226 121389092412000878 122803197541555394) (.w4 21471849347875402 5700046519599110 166566436261797834 77057269004444342)) (.seq (.w4 118438342589613946 181766188038562366 264942095195771954 98279493926329714) (.w4 122796415916246690 246505329595976370 41447381681381830 22025423370650658))) (.seq (.seq (.w4 312649286030787174 375141335140338682 289430297740513306 264946415942966682) (.w4 97331176735056558 122098054081742578 181903893084186850 181486555533481006)) (.seq (.w4 340099942657232266 367681350751691326 251959952127502762 503595691740602) (.w4 248755342506527690 371484823343138470 265931604130993534 151652162272303958)))) (.seq (.seq (.seq (.w4 255657913514660050 151790000570044542 363606753838566946 58064850609678763) (.w4 113648393343536606 60027779391096458 59183006842947238 59746064171337358)) (.seq (.w4 367967945343960734 264519822592120186 58096891136249630 179088525144821841) (.w4 299982147584589974 47781856912932882 72412437847548150 59463412108953490))) (.seq (.seq (.w4 73537148049883246 274801054967727382 189789375863791082 153344722881942790) (.w4 121675657090370866 265649510659726766 245944664582069634 44795485959955350)) (.seq (.w4 5279423307644998 5982733015123270 3871550092936534 267334486513753082) (.seq (.w4 266916753645574978 22595872516545962 82086608226944278 156150942792747366) (.w4 156290945895966090 31315051150643562 21464049689234814 47781848322998286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118017444368683462 273250846747069710 245518792651907558 82831491811050774) (.w4 94091272576769234 104922007478406530 59322644545996426 123639350371360234)) (.seq (.w4 193451170561203434 144577475828063054 179656474387614214 373591281351336166) (.w4 72411810733172098 59461762820802770 306747670289645570 258749619985522154))) (.seq (.seq (.w4 245524706972601650 3870970570546594 363602806801506746 87048501262062195) (.w4 85226192546662818 287035067549297166 92678726428469394 355716675544754574)) (.seq (.w4 74664671477434522 87894081312066134 58900462146226334 72698882290681490) (.w4 90426041801181198 258186983346216758 304634087000972382 245520261681451634)))) (.seq (.seq (.seq (.w4 271561266924559746 303782390457107074 102670242104677754 100420700295768158) (.w4 2325980616264490 47780538696017282 269451282337562786 267338931632676026)) (.seq (.w4 22598148917631810 245944664616403054 85226192611944542 287035067549297166) (.w4 92678726428469394 355716675544754574 74664671477434522 87894081312066134))) (.seq (.seq (.w4 58900462146226334 72130176905447058 261146383525808134 258186983541246474) (.w4 304634087000972382 264521179827212386 320537741003656578 3870970524933666)) (.seq (.w4 245944664616403430 30721028454811690 27937248397558422 2463848791737134) (.seq (.w4 71028023827246 299992219530502582 245801723556070874 3871678962670974) (.w4 245944664616403430 354312435117303902 363042661364075998 261289461540131514)))))) (.seq (.seq (.seq (.seq (.w4 304348565927435518 179238488128168462 48072115252432674 193451170428165470) (.w4 189367180700883790 166186885765999018 121527777160139113 21885317261495598)) (.seq (.w4 59462733506347022 73539085079878558 128709310320025066 160234700929833782) (.w4 245664778741024022 320537135364775290 367677378020054278 100566711998457950))) (.seq (.seq (.w4 89871304045430642 12600512933465406 293793125453856838 12738879501968194) (.w4 72183422714018 306739600046098054 190493084855115394 264516798855319350)) (.seq (.w4 266916757940280750 189372072599164282 160275911255075242 119136906049423145) (.w4 90426540016608466 362049689688180778 29628924551172962 28077981615066490)))) (.seq (.seq (.seq (.w4 31314604416246646 164878861890555074 120542339549565630 259596123521622934) (.w4 69001882824547534 2467400886716922 174585015476486210 357665575872070)) (.seq (.w4 272968693087931662 259598211023707734 270717877066603514 118860756868211202) (.w4 245805520526970242 271420391946132858 189928373782648114 5707979580047470))) (.seq (.seq (.w4 320534511245262850 107315536834267742 59322666072999946 58759698919786802) (.w4 269443723250173754 245944664562143014 164848102580100446 22307577108834650)) (.seq (.w4 93381748143492450 59322666037872362 58759698902877874 269443749020764238) (.seq (.w4 100567901712387878 2323124325258218 168814778362826026 46232786763711086) (.w4 122801050228294698 70026218672038346 284393634 0))))))))
def a9 : List (Nat × Nat) := [(2056,104501592694288250692677367431759045615078119315406450947118055431),(2666,5152326303140631600915955342098449),(412,62267206711389542652190793),(1345,23204014862478477072942195858289122928704104939537),(341,4868092776104934688936450354069521),(550,4929044571571622416020749626045619938540994618),(2389,318525399244905988947829092354237762125841),(1138,23204014859754390063684989954238008015814029197329),(1139,184317302669863821043592059002707861184773735270150534172294774814),(2169,50989235966375692912456022295549186407013167958317014725358620746120354985100119201705709613574178090780434652921039036003310541600676995080)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3870283132641765 274799306963486358 159953981815856618 264519736612949798) (.w4 245664778743647618 193451823397412218 375282291876502350 153866150377105618)) (.seq (.w4 337848310352128114 47789674036793542 48061854535984470 153619669632492046) (.w4 160233524023332998 121675631416644870 375284018334997314 51832360377721750))) (.seq (.seq (.w4 296895066841875806 305935607999171866 644470586024769 296888800484855902) (.w4 191059479175307462 267334572469463418 189512810107051394 73543023792561526)) (.seq (.w4 269443731840370698 245944664562143018 363595990793133406 57633236336945267) (.w4 22166173744039054 31314604426986098 261146383589381102 305901944216559118)))) (.seq (.seq (.seq (.w4 59463386371656306 102668115922060934 269442610841192490 190070670452138426) (.w4 253261278738715962 189369877876382746 121675657090377938 245944664580758338)) (.seq (.w4 189408571300719018 145173783780993421 337840411780256854 261282710102812750) (.w4 59461762820807934 79665484338098 306741129312405142 182616161872715242))) (.seq (.seq (.w4 157700446828696666 320535408777696334 267338957538142418 245944664582069058) (.w4 361458837668964778 2327672693262854 70026592365120810 5701326734561910)) (.seq (.w4 122796587823335066 303509007250423810 265364161644800106 264525938645081518) (.seq (.w4 245944664616405034 285883338998091194 71500734071758 264527261542187170) (.w4 265508773171502510 3878426582785406 363602806801506746 72138719791980479)))))) (.seq (.seq (.seq (.seq (.w4 69737248748537610 126314604048484298 255231500403154878 336302543026592858) (.w4 264519736508485050 73542843301174646 22167118681384327 121530632997904630)) (.seq (.w4 63438821213807974 31314106211828309 375424841688745002 351493812334955938) (.w4 59746265772395242 364019324015281818 245242553264709098 265364161462347142))) (.seq (.seq (.w4 22596181821299526 245944664579843010 360614945314768150 147854423178939690) (.w4 59461763039171578 74142186151870 364026775772792470 137153581063413378)) (.seq (.w4 267338957402482054 264525938645081474 338027358934472058 177127928371286613) (.seq (.w4 120825897649775622 119001799509878118 69039587353894726 355013057020757874) (.w4 147990646699789114 118571404808618342 98314827483522822 72411389913533062))))) (.seq (.seq (.seq (.w4 15835392014224294 59743237764874630 72183422715538 59322644545603230) (.w4 73543560719573426 160798436762263994 121675656954717574 267198267276991918)) (.seq (.w4 367677377969069166 245944664579843010 359348307919579562 100280075464150314) (.w4 336296581439628098 285910022222847830 48063662602128826 154608353929142706))) (.seq (.seq (.w4 337984976106885406 265790905296562386 264525938695019938 363606753925338490) (.w4 118582425847768455 73115262242596222 5701326513181622 282259295856297626)) (.seq (.w4 123646608801464322 303783335597253042 183456936182877926 367686517675725014) (.seq (.w4 266916805203402078 375284018334997930 297141852735218582 294356986072597374) (.w4 347136847164416950 193452948684086694 97323106444843854 378799353638398046))))))) (.seq (.seq (.seq (.seq (.seq (.w4 321628371729063210 31463897609079606 143632921296313650 264518869218697542) (.w4 363602806801506746 492978828910919 296185856304685886 144894323154821146)) (.seq (.w4 74804550166716742 104922759016287270 58900470762245366 58759729164387994) (.w4 264524332362172054 267057529807117130 271553673362480554 303782390568650006))) (.seq (.seq (.w4 48070577728460154 299746761963408230 367538134915026421 260860166684870666) (.w4 299708274908535998 271560802838055782 299737132822367674 180779118498097237)) (.seq (.w4 269451209378304114 159141142046478451 255375961661705934 336301374695873618) (.w4 367678155174780862 375284018334997854 299745495155940466 124904535992639733)))) (.seq (.seq (.seq (.w4 100283052082791466 265508768935120290 245944664584428654 126498913798004062) (.w4 31455599594111705 297453455539635578 124908122519576822 256638445981867870)) (.seq (.w4 265790252537677802 244116662080576934 97323106444843830 5277756749686411) (.w4 20900189183738034 363318192346828078 266916805066951178 245101819993981570))) (.seq (.seq (.w4 57917253923672035 45389324243895622 21603880920088598 143064460863275606) (.w4 126460589981769866 266916148054919210 45818339620101546 58906118790650866)) (.seq (.w4 97041700201105030 59322666067363850 265790196560240106 287358839469577594) (.seq (.w4 123783416680354273 47499858066474606 21886150485157966 122801049979650062) (.w4 116750515065791042 193733375491245722 299707931301845814 265790849443634526)))))) (.seq (.seq (.seq (.seq (.w4 245944664582331810 22598148907542954 363606521810723778 71672306377031) (.w4 337849693132751822 303783636042450130 363599074523813242 59465151803065555)) (.seq (.w4 304346629030089022 93944422167584234 73678783229928686 258890434616433910) (.w4 142821653686587354 142747721098798189 17108330374431954 264525380095511994))) (.seq (.seq (.w4 363596699406898554 4859061947901039 494498917853074 37508471324609222) (.w4 119699044406593178 122796368525724450 308570802498118090 97329987053096474)) (.seq (.w4 264519736742842670 265508768876404142 375284018334997922 22598148907670638) (.seq (.w4 299746762172737746 89440488538711277 125893795863660574 256221885660597950) (.w4 116328490329939494 145598573197988494 262553805647716322 134306761845840718))))) (.seq (.seq (.seq (.w4 43425527702556350 123638405624964438 193451750418351446 363596699416468302) (.w4 156571411445095727 99712525863813742 59328442751845418 304348566016166690)) (.seq (.w4 128427779510836714 262834743712354706 193451780428995934 22596186107485006) (.w4 262873539966344738 151930652302844481 367685834705931810 256220412593380702))) (.seq (.seq (.w4 299746762172736406 96336951924165313 130818581460887402 118571404808621590) (.w4 41587938551997250 97323746415418362 59472804065680474 260865659991297558)) (.seq (.w4 306324474223992122 265649510659726766 271420065519705506 245944664616410662) (.seq (.w4 258614095230642270 138247355680496830 306324474341294146 260724480261299310) (.w4 118571493929101406 7901755804974 0 0))))))))
def a10 : List (Nat × Nat) := [(2173,42706013411889115428102718766247706671),(2277,5152326312208018267134212727619601),(2031,3286032640276630011515793341390865),(2288,345766765810154256806593196032109672906769),(1052,21377004035844486120225017849443010894570763796508),(1130,34397932762804825116818452149844475934),(898,22107721380252605897009732814677121390983522943023),(308,2576175539132138807542403314303010),(1014,21376970561587155066667543498861281836167931871260),(1099,67707483773790541010509854),(943,22107821758106662882343231280160616734459907489820),(1865,4929133147136477381762331382611985),(2129,345766765161087428350695971711194774093841),(1852,139654285860990),(16,190084275395131339019131682337906479545152934760398865),(1839,344237713783796297118531555540421444292531296229531656)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 123923136161718905 6123552029615570 124907473795743758 248762519417324586) (.w4 122796368523757206 306880337569848810 2326732110761554 267338957538135346)) (.seq (.w4 266916749350476610 256079365698035114 363603257845678722 158550128915939395) (.w4 299708437881753338 375284585432949698 363605083192630382 142217175618593731))) (.seq (.seq (.w4 257339315673565098 176983260776834470 124908122356779834 336866454899460642) (.w4 272266264287717078 70028009458175362 59322666032892838 351493678961330822)) (.seq (.w4 269443740430568170 192185112969287034 265366373445734206 257200162043173998) (.w4 28361780359138682 56370533102718430 40465706562421138 57219776982221382)))) (.seq (.seq (.seq (.w4 144045263887598730 296745009229931602 37367214071022458 304491051743380522) (.w4 122796519103863710 121675511070924630 104922170629891846 59463412091521234)) (.seq (.w4 3872091313995778 303790091668890034 191337518252099626 264519736642703650) (.w4 265508773171502454 245944664581021054 93631480318598254 104078188087806898))) (.seq (.seq (.w4 138559761804626742 16827186094474014 367397835553440634 12459255717367270) (.w4 5422071961944702 118863960806981782 255516699270119534 137996240601679914)) (.seq (.w4 41587938551989042 129735876054686714 61855949436029617 332637041670294526) (.seq (.w4 9219162446299986 133500028256584158 101131269342302050 352722162486798) (.w4 95499678245520542 245664778743647674 265790853757082442 245944664616410530)))))) (.seq (.seq (.seq (.seq (.w4 73543126826687570 363599512477043406 1618500445441639 321234174048928570) (.w4 303782137296782166 34315859063674234 138559645825050781 296745675071226830)) (.seq (.w4 365428962625265630 296045170191698442 116743956458973390 260857456603760282) (.w4 137995351573601594 306324474459659350 265650111955409734 271420065519705474))) (.seq (.seq (.w4 193452948434918950 331622039166065486 321771205000759766 142324099834383374) (.w4 297589799540820362 365425049580932450 297628230937677942 175015688976009129)) (.seq (.w4 121386794617734878 319404586694414454 181059734415016198 352722047279370) (.w4 267340151527376030 303781986975292834 69738266669421946 264236444771224006)))) (.seq (.seq (.seq (.w4 116322847872984646 265790252483806858 265647891495850714 363603403850718022) (.w4 80155093148111 297593943880706194 245665444460963926 266916753663925066)) (.seq (.w4 169805683416170606 289287704844902370 59464275579706190 264280915053315734) (.w4 297632714885497805 338405049771820609 71260000682006 29634920306770718))) (.seq (.seq (.w4 118010327638545262 282534152217365982 355013056770547738 31323173005495098) (.w4 46232787009344538 108584871724786126 102670126008962282 58903820823235278)) (.seq (.w4 305761022024684902 265650111955409734 192185323442347394 303781987025101762) (.seq (.w4 367688141087643002 306324559294867550 264524216233824566 322083607117634670) (.w4 363606522117563286 119416053083446655 31315686765429542 28781123790508406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59461599717952274 295198692188818702 100283683451509662 73538307749907094) (.w4 161360441980294530 245383260796686482 367682553358916990 265790849443634526)) (.seq (.w4 256083312821867898 363605130497170546 138706143057845063 264521982974431730) (.w4 363603120392445302 134484018407183711 245662918944821646 265368606984967518))) (.seq (.seq (.w4 320537448955718058 375427361914595422 245700285316663338 41026736682376917) (.w4 22026093385547798 180215309484884558 72412438120831814 59604140997805970)) (.seq (.w4 191481575961331350 248620588016537410 154498368386571290 40604498447500873) (.w4 265369594571980802 295170758803135866 256080083064785698 8796944774433486)))) (.seq (.seq (.seq (.w4 133633953924186590 260868426127310850 105767776652296354 365426694635856706) (.w4 104079240354401206 255231672211679594 57922485389696090 97323106652851678)) (.seq (.w4 265790905295767594 253123960105409954 277186273860459550 245944664568046010) (.w4 271599264454607490 316872815370898401 115762096846733790 100707192813725854))) (.seq (.seq (.w4 124906288474040074 116744789675018402 95493523378086134 269451209610430102) (.w4 256079352885874518 253124050292644978 45814766301944862 251859006102372994)) (.seq (.w4 265508777417842374 363598928512228726 351643779718355951 62844023820724114) (.seq (.w4 97042310058412942 296889294458652422 95493510531188378 304354235374831254) (.w4 251572171146993130 265368606795698470 256220412491144002 124208562502966170)))))) (.seq (.seq (.seq (.seq (.w4 193451363871293550 277183881348717390 71022881646686 31314604412961358) (.w4 356139867318329502 59465400706474182 59323765570478326 269451209610431334)) (.seq (.w4 183736899355742426 264516798748760898 256080005716974966 253123960165309554) (.w4 3878739983539230 193453507011617210 363606522117561166 56788811627011063))) (.seq (.seq (.w4 31315656674706562 356142104999298478 295199924925959450 102670911983912602) (.w4 304354235339442218 154885830281860450 277190169331570002 248620493619137994)) (.seq (.w4 320537444660880322 265509421731616122 375284018401189238 88886750493649106) (.seq (.w4 38354768818934542 38921506921447678 123085024592856106 331377744583927926) (.w4 246227745773258794 70022121020661126 59463798654307238 59604149623654038))))) (.seq (.seq (.seq (.w4 120545031748954206 261005641781027458 307871517258226918 118863918191414726) (.w4 90153387775469786 342063657640465166 38921506893537202 123085024592856106)) (.seq (.w4 296744996573749450 375281712091570590 111115586501151346 4012833096666022) (.w4 333910920317436854 193452063723292294 265931604130989058 246368483345639526))) (.seq (.seq (.w4 367822186947220226 118158976387459178 363923056631294162 375319821309252989) (.w4 283661654388708733 59746299027237290 193552468525787154 171071642153065870)) (.seq (.w4 357410842568069887 77064377114364326 165444607784847226 193591933802844910) (.seq (.w4 308429991992171918 261845474161954234 170083954145306542 41306455284056442) (.w4 264805678454742010 246222995456854158 158438782 0))))))))
def a11 : List (Nat × Nat) := [(243,16991350496623393314820672961026028183225309970444),(2356,9087076633791197478500598304464960),(771,153542914238057620488855725),(2114,139196523024337173745310829134949016131527509343870990),(1367,628946083070044780036671537225),(1745,348740419580902922591715057720830666103275193306791966),(2109,23203814049590796558351945667301129653281496621086),(2097,42540204765376978790645343259458617478),(2612,628946081926346630970648805393),(1747,35273556915212251609932026204131013790993473005340067434651562169499441960780314804866544976760258572),(2585,856070876659296452034786841512474767477460420989035969492898195685393),(2666,626063027481559119),(276,510092957822470020024754716718),(753,42540204787665339516536114138085212256),(1215,62267206882551068308865070),(1211,1671698534473905516179401077635784214588345754703942149974694964887598),(1208,277758561566916315438648237790707101047761901505037541296454649898159623738682086112621003374923199299588)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 170649257818264073 124065299602281238 123646205272990270 357827510239569846) (.w4 268185872388035326 342767104489102778 326722519726630366 212852151485618)) (.seq (.w4 41307717700485122 246788140310529182 193591869376371546 308429833078381966) (.w4 57782821672620551 302661228177326930 13309358704103418 49056985736355726))) (.seq (.seq (.w4 72045934478414 251991742101520394 3033937227619738 165582613770083158) (.w4 52851881386382102 103797653725450990 59464275429886858 120544105097661158)) (.seq (.w4 357695246723783562 59746837039219794 272405726249421766 118863913841267454) (.w4 367680294254087622 379220539630389290 170542437610228822 63545198966284161)))) (.seq (.seq (.seq (.w4 255235177048775726 122937973820396039 105486151604702282 272687196713192306) (.w4 283699110740432258 129832448363007645 16681144060415474 52856124815779326)) (.seq (.w4 70444067250835082 37654869753924206 351863080813646 41589205677186498) (.w4 118152748808874206 255375918831831082 265930998521863354 33425233168637322))) (.seq (.seq (.w4 246369097477062770 129803329813286550 122943295088566674 162343860645726730) (.w4 93945475478785062 360924520949155482 244109296208514490 246362075273041282)) (.seq (.w4 131386758541418050 118863913676115602 73546558377758150 193452062933231710) (.seq (.w4 363603425326082270 92537602431295107 122241097990734458 72420113187676918) (.w4 73538964852509606 131275651783794058 22309715927831185 66080551241223522)))))) (.seq (.seq (.seq (.seq (.w4 78753952995508339 69878059259856898 76774105986435278 93241427238783990) (.w4 120542339651015314 72798543626439986 145736888621009518 333199733871944438)) (.seq (.w4 259590419741343894 270718590077443566 94367382989118954 131239522570274658) (.w4 251991742063378602 118860263059430246 260434849150863402 367827559907138798))) (.seq (.seq (.w4 269408767830723870 111397202341504274 76395114047801466 163467277785048057) (.w4 49474881555859578 56226389837811150 57211311657265118 492588003295850)) (.seq (.w4 41448146000085002 40326717143712930 329679596085779450 308855872339385190) (.w4 274800136076989818 124068043937359070 265933339159898326 66535067110546826)))) (.seq (.seq (.seq (.w4 143344909388155973 249879683623757662 248754818764572118 71513353159646) (.w4 331094113259029490 123083302566044854 349810850865160938 118855568772375754)) (.seq (.w4 246087613798485446 33284937868188502 367958290049867394 2613498447079638) (.w4 62278475591394846 72412828699003814 59746063896741530 246366877049489054))) (.seq (.seq (.w4 41166811867097182 123076233102689482 178815991992747230 162633534763245070) (.w4 120542339549565550 46515984131886386 33284938064008570 248753783677420543)) (.seq (.w4 71513353168246 331094113259029490 259036360421483702 265924117868259030) (.seq (.w4 46522898921626454 363595428096705538 123778627765312711 274377837562233842) (.w4 295345928042520178 302796708573027490 249887319869424638 94085293828934378))))))) (.seq (.seq (.seq (.seq (.seq (.w4 77760801709557870 62279540598835210 59745488402844918 59463386329843346) (.w4 58759728951920286 269453150650697366 193454155333043122 246368483149946498)) (.seq (.w4 118160346439814598 4159880084792282 118863917910918442 249925691337418854) (.w4 121109975304438201 317301521632136534 118289891306176626 5700351467126930))) (.seq (.seq (.w4 122239680539328546 295347229643312554 145741376745577682 371206445253338314) (.w4 72411462927453846 93381460367706002 59604140997019298 269453150703519366)) (.seq (.w4 73538964945708574 4159880137877718 331339155440077322 72413442907380854) (.w4 59604140997805970 329681313899808406 346992007822216851 109286046411989634)))) (.seq (.seq (.seq (.w4 59188079113472602 271983500829334842 329681313953553898 124062855743478630) (.w4 367821053255551018 4159875842903326 35818728053841107 57350532947715234)) (.seq (.w4 123078663798326870 295347229351675498 349389076384388242 167271493861713986) (.w4 118856487576339070 46513866671459614 300091516015018874 329968651470048658))) (.seq (.seq (.w4 123223193690512910 131246858664608358 113647804713609042 77759302780521074) (.w4 62279540558858250 59745488402844918 59604140997019306 367959973688444582)) (.seq (.w4 193453751909948906 367821053255551018 4159880137870622 131283988340606250) (.seq (.w4 106189435328603825 60026362084789406 58759728952444554 110980995106383539) (.w4 59188079113473058 271983500829334842 124344012975447530 185291862081213074)))))) (.seq (.seq (.seq (.seq (.w4 80433237699397210 40322559928238090 329685256887668130 31318096445774694) (.w4 367821212072088510 266072337377201438 31709042731582762 365433605380702210)) (.seq (.w4 371205238173404566 70018981435869930 59322670315800226 343337325900399562) (.w4 266072337377203578 363602956949069198 302237486525226935 110834115834225282))) (.seq (.seq (.w4 261140207142767190 281125334228081914 367960227290226638 4161610824490150) (.w4 109610415188935978 331375639888732917 68189522960387734 59463412130712486)) (.seq (.w4 73545192523368094 363598060725796982 261005641569832595 302237486715445834) (.seq (.w4 109286046411989634 282813788970617762 131245930859535926 244257369481088042) (.w4 73539123763552182 118160346482026602 250865992483939290 360331872610229458))))) (.seq (.seq (.seq (.w4 68619724128845894 335176600046340002 259038074110157446 59463798688522798) (.w4 59746064171337366 300513066967434910 123078663775389266 122380259407108970)) (.seq (.w4 104922170814303274 269453150703519386 364027368613684766 46513866850897202) (.w4 330771627051520958 59464979808723586 261005650127030390 20767358881828194))) (.seq (.seq (.w4 269590894797857878 258045932601156690 281169413710613958 122240604069503373) (.w4 270716854870418050 111115449070197954 94084821349633062 59746063896217226)) (.seq (.w4 302060161519781534 349386473634072170 110554401823984646 302237434903331454) (.seq (.w4 123078664001232502 257910460693292666 98315918461438070 104923188551420550) (.w4 59463386329056930 59322644545603230 71015914 0))))))))
def a12 : List (Nat × Nat) := [(1211,745941488475212274191354602961358327799866),(1153,11318141694122000774301439153537054),(2015,51156259578775909825127663688009478904851125084177),(2585,12756450126458651602786583326942795665176448767615262039195665),(1952,18818640139744290093250562317910905323905272127502),(933,335256785865558750427719501527591338872088817029210129),(28,555376716108964548624018155129268798554136),(2372,581894085671011273674297786502),(542,616568497394329203756208824455),(472,3855430130459502190903829756736005693169061636599194992383563685547350787884786630673),(1841,2202019629912624850762386560677846362773166461620683014993893963037816945021242822498067726457385377587142667),(1775,57449944036089499935285033416050223474076514457535962483906970763897080102929),(2476,4315542686436614059675462054681523138377957496),(1844,31583683626871568520087114241006843044573678418846644257244309822910280133307050177609745),(2029,31583683626871568520087114241659735187085908855189321177321877027857299902552652202131473),(778,17499958453106279432656119473954606970026083602308247311020533450015269396513881107467090357613895684),(1997,3885808418012277621834614716227678646340317163907770257951182512788104987570780585998),(541,23819936294439317111575419134490237530996579343948104326950394671882098273946924686191525414247993077044950645465474487757680164674442690565)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118158976392300661 244398102488088694 302200899008142178 330806844483243410) (.w4 363599087422741758 185282666785181079 163477659008308374 120542339549565586)) (.seq (.w4 123078663833461134 105632498292819594 310822477749756490 110973934185941154) (.w4 76071457969474594 282820978714150554 281125458967862838 109571588827978594))) (.seq (.seq (.w4 177822772216267234 249887332875706294 73535464410515298 367821053255559270) (.w4 363605156310879518 92537602431420259 25375559176487546 121109979615658382)) (.seq (.w4 317303235534325542 5140528245968810 343337299791511702 313922593755701674) (.w4 5981388382995174 41728676035362830 123364098721121446 314910706554703250)))) (.seq (.seq (.seq (.w4 371205238363459634 367819670047754762 70019750396896218 59463798654307238) (.w4 58759698893964950 269443740430568170 290176612894053754 29907143900996621)) (.seq (.w4 167412235459690958 120544104845354742 52289348050560282 68330148751936582) (.w4 186275551357898050 261005641710116102 271845134211687774 259038074250930022))) (.seq (.seq (.w4 73538943406252590 72412828733217622 58901510139481126 59885633174439558) (.w4 59604149623662418 333908734519354330 269443731840370850 31319737123018106)) (.seq (.w4 84937893122118594 52293827595405838 108308159719216298 22451003245400618) (.seq (.w4 31317877284995706 265220310373934039 354915857327260238 145879515627595237) (.w4 336612506286489686 346285017507500937 1059837162881626 118861482607444114)))))) (.seq (.seq (.seq (.seq (.w4 284229835321966702 57209834414220638 351863068491946 123364098721121446) (.w4 123078664001232502 257910460693292666 290135763259827974 118863918187874346)) (.seq (.w4 70019750478551894 59322666068937638 353323257719753886 354167691240082054) (.w4 269443740430568170 185006946963499226 367680294295897954 5673539393758170))) (.seq (.seq (.w4 118861482880992850 21604877631258667 17110992960291070 246087016730928670) (.w4 373211730837314390 291123210608255881 41315289757195166 212156382250014)) (.seq (.w4 284219531685199874 246364600785771926 251192328624085842 92537610947993901) (.seq (.w4 18199158454422598 18798816634274090 633320847115238 33707970678555838) (.w4 116184479985533414 35115302900665814 46239929325257190 33747458723611874))))) (.seq (.seq (.seq (.w4 363603386445538845 80012614383345003 122238877635911718 259459170085840506) (.w4 249883862547242186 90435164553160406 93389513676359722 68190515115001798)) (.seq (.w4 59464915349736534 59604149623654038 246369058822102506 322925772998907018) (.w4 284508926896023863 42855233111261766 57354303928729614 120551509386790486))) (.seq (.seq (.w4 46239774904487366 363595818758636410 373165452835857367 274235369399721882) (.w4 336584279873359250 16966738149450486 371200556850676602 353332273071463786)) (.seq (.w4 111115715330902762 59745913582848934 59604140997019282 333901501506455182) (.seq (.w4 246226139561142490 73537367210007386 367821053255559270 66543502764870942) (.w4 251720252916181265 158830371178879978 118151881260440555 326441228115085354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123075945177482106 274235369374156394 159393166536413614 155455622218589898) (.w4 120542339549565258 74804975425362922 75930746259180490 111114620127479474)) (.seq (.w4 93382886257134502 58900470735898834 58759728952444570 269453150959240854) (.w4 36107281107715370 158828159348972370 243694445296030110 322925794473740130))) (.seq (.seq (.w4 363879020605541662 360227725819095134 331758288318565358 261853090134821342) (.w4 88034466652429998 98166195627035550 270992278286049598 111261301987286590)) (.seq (.w4 121248952176674466 328557573367106058 12465954773375834 109002299412123582) (.w4 86908098531763598 64108608215001086 59182980749394962 375279710400872450)))) (.seq (.seq (.seq (.w4 122796961392566742 90425891481915806 73539123790024054 123646200978022974) (.w4 59746459311738210 363598907091789762 162763332795408855 9501371785057143)) (.seq (.w4 179697684420039666 57776533586511229 377530028509958650 31323147432034890) (.w4 331792277434602482 122794878324378918 246372425933855626 4155383329529266))) (.seq (.seq (.w4 57210972289303146 494103813881866 193591946692592802 122943608747007374) (.w4 361910730334251102 144617740063282038 80442994922721810 285209487310921970)) (.seq (.w4 103803834236210650 73570704097450 41308267510824970 251993468731065502) (.seq (.w4 244679642075834426 193588162822740766 266205085968968106 118152907735637386) (.w4 272405678958512170 38321265142865474 119558534368395534 122797073114010630)))))) (.seq (.seq (.seq (.seq (.w4 60839284754550182 140395374994065374 276338438809918742 285207799494417918) (.w4 13300240418804742 321519763575219270 270999446359313862 264805098615016890)) (.seq (.w4 104921058141871474 58900664045209242 322925914727713502 298435027337543966) (.w4 118854078079238314 246366881426771298 363598971330039210 23722798747652631))) (.seq (.seq (.w4 286762375682393454 276343231975984574 27799294216840262 12600384077893058) (.w4 316730213942887490 122939167532196082 298301784828480938 37647696991161222)) (.seq (.w4 12878663483457782 104921474773876906 59461599568134146 98165667329672342) (.seq (.w4 265227933958609914 248335045808823654 246223562510114154 124063723314551634) (.w4 272546459396540458 357686231530147258 111263904573885794 106054998560933538))))) (.seq (.seq (.seq (.w4 62463356806434078 251998180453851973 70375201375386 266636275173360230) (.w4 36521538511674774 284641572351443986 288450339737668914 123779996742157462)) (.seq (.w4 45256686742864722 246792044201181718 317720787917282090 168538607680553422) (.w4 304772513617351238 357695246721681638 106047520804506714 118158976392308674))) (.seq (.seq (.w4 66507876007618770 257904348915083203 357722365214656162 48769841205154961) (.w4 185426930182586722 88878423396126766 92537718352710106 140991297528077094)) (.seq (.w4 308893212846793289 95070396370853433 105063754190883438 131387668935811658) (.seq (.w4 123649336164820918 73545192710675694 67345647981763622 244398102488088694) (.w4 193591946687617882 167353742 0 0))))))))
def a13 : List (Nat × Nat) := [(541,142240265812966433104990762169812584067041837605814049201973037673198220507271852051792565071517558382597),(1775,335256785887859495626250124669127130931713473373397009),(2521,411090013235424707124732711947142466486276),(2391,560820735559765973877252888698031672795149),(10,18943527378984562762885635021633323015),(1784,10244928932439244750711511346400479292724029079430450479464458),(2057,24910555972495559618347927991690905565449009215004943628632128),(249,271644560989270672817531718554686299863625234802376715),(1882,5976956767757219782660),(1786,23203635741638339038793233395579146623212534915086),(235,3040839352111107107801070266375767074086369099552797220928),(472,104500839435949273930027690614315767514338430296513179869738418193),(1127,1483636042636528378556357563773508773689673533003712430110),(774,626063027481559117),(2165,12103692860017742177252539750832864889324495963251503679127569),(1245,505135757794418721768476106791),(2257,15347183444480960504806498926854772287352321884167),(435,5742839391620254695925055337898724919471872104721790540548930275779903496),(2062,699649459674506104833876909079237824430114),(2544,104500839435949274660990382693205603930622913772846529217143488529),(2541,41016088400863488556311168581691315669035440455710),(1001,2746462505580174513807408752026077384019135121424193298437),(2194,5352527337004848413977408427584940382543298656),(1276,474337550488021684924544127235029894900802399188632627118217797896504587711561745)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 355684301384127473 95076611108577946 87893437065923822 88596055009069262) (.w4 167269350413240450 322925845691567766 131415684977859622 195134359506199285)) (.seq (.w4 260303615161764454 314944804585022198 124625501661112809 18376646904840762) (.w4 46517440131047726 352425916832546 246791305701426334 164595887906263623))) (.seq (.seq (.w4 256362932399054454 108862670167287982 59745930752362946 105063754232694418) (.w4 163476482180189090 140951036351419026 5982088735164142 41447201058127878)) (.seq (.w4 251994220297913494 253548440190134698 244680243204131338 179655413519027602) (.w4 246786791524604762 246649906596748062 4161168575239550 94233258738559070)))) (.seq (.seq (.seq (.w4 93240383534336642 258045971044443354 115758390314438567 123781685574443706) (.w4 18507540384648570 80014366714045774 19211412640567206 37084343214080174)) (.seq (.w4 124063843575858218 244679581952576798 363601209123216218 42573113890082727) (.w4 115897882269909546 167270312481587670 110692476395659566 280850027012359086))) (.seq (.seq (.w4 366417874457533646 116463666853519678 59745930752363542 105063754232694418) (.w4 140950499699133346 302237486671270470 246649979735182998 244257369479256922)) (.seq (.w4 266205085968962942 118158976392306054 90433248925255722 357654626221098874) (.seq (.w4 280569694572715246 115337925881175730 59745484102765174 93522399704319634) (.w4 22314517774666330 90431573952630114 366418358731114362 59745930786048022)))))) (.seq (.seq (.seq (.seq (.w4 122239934040181686 298302918424731534 352507298906618 251993799391120802) (.w4 118860756995739066 246229648408779814 131421148272336282 173459334582308777)) (.seq (.w4 358247682569211954 298861049723685342 274368745116600550 366417874477588082) (.w4 108863842482331966 59745930752362434 105063754232694418 122232413747874722))) (.seq (.seq (.w4 321518466495094670 5981886846279570 122793469327639146 251993799391118490) (.w4 118438333950135602 264806997008128854 131385963900247450 121248105797325962)) (.seq (.w4 131423484664285226 59745939375989401 92537744096560786 343052736804227542) (.w4 248754655277286290 266493944187260322 363600947129947518 342908627721554967)))) (.seq (.seq (.seq (.w4 246227745915217430 145849692594181502 69886434715311074 62423031112863122) (.w4 185001672864238170 357123818476709799 108870916381542870 264946759414514978)) (.seq (.w4 67348370876078938 118432840681458186 111397116298502718 124069706269264810) (.w4 113797067884109491 93381129612888802 9087477825899098 89582153836204078))) (.seq (.seq (.w4 49477866569534842 49894066046832078 498235560494682 41589201320607754) (.w4 80442995959202938 246364759729183738 193591946687619314 266072337363705230)) (.seq (.w4 111115607097190494 94372854941550234 58901527532478010 258050068427515098) (.seq (.w4 29493095918509223 85506599239484054 28788334874529138 71113955803146) (.w4 363602828327846942 28359310587109171 23332665499126258 59745939375989401))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92256269119850130 28781248274563734 492592058401182 327145436325544518) (.w4 246651504395623326 163472019445062502 92227751862279002 28781248274563734)) (.seq (.w4 492592058401182 327145436325544518 246790713037626270 246365962136126330) (.w4 123779983848613982 212010365427462 283939388196069094 173323583643779730))) (.seq (.seq (.w4 92537507864447374 85540740002548286 89866545251422253 33848596537215486) (.w4 296746413931831090 266072337306295138 123642872280449914 363602819671851490)) (.seq (.w4 57776516435189555 49336665191417018 45671060888690566 355505194075334) (.w4 37507680979582990 266072337308132434 363599074338086286 355154829329990047)))) (.seq (.seq (.seq (.w4 212856473984774 35264831891767310 185281347980428410 353331074830765458) (.w4 95071645963069266 59744878486424290 93522910810146450 16968378813581914)) (.seq (.w4 167271493817273786 124063774645486206 4159493400110042 246790713037620522) (.w4 31322211042402878 266210867181065150 324760380038293598 124343080666073314))) (.seq (.seq (.w4 359093417697284754 15834258124112458 70383796815450 41307726343897098) (.w4 251992927825626270 246362392856563142 193591946687619314 266072337363705230)) (.seq (.w4 163441320402027386 167266889567380670 336021214138666430 185282679434847270) (.seq (.w4 58336563209373070 12737225897477298 122797253239832738 326440606387863574) (.w4 21603881224578106 123638401083056026 122238671471191054 296745950117699982)))))) (.seq (.seq (.seq (.seq (.w4 246368500526027710 193591869376109354 266072345670255914 118158976392306054) (.w4 177868097244306470 175993004475880617 92538594491173262 90567392619235902)) (.seq (.w4 373310493731129738 39054741073895534 90004366313328690 246087017019805050) (.w4 26108073253077330 78997830656655374 295339880866061566 292532844722721602))) (.seq (.seq (.w4 280565867461936746 167412888362355998 363596570329155098 39056416445997179) (.w4 89866180035547186 292495655643449854 21744897600195930 41587938597608702)) (.seq (.w4 341332521969324694 186275813402412754 272265040070118406 19924450175032482) (.seq (.w4 186133297934175682 105212081159874250 116463172968058018 79307707227245282) (.w4 59181937122412202 93241440128141926 352722092892270 251993799391120802))))) (.seq (.seq (.seq (.w4 73538943591452102 265227886405688358 308433720024178930 246366881341840210) (.w4 22312000880186506 113832539776291370 254956068673363137 72136525133585478)) (.seq (.w4 94226740006030574 93099654635653326 186268812760123994 337559662651966686) (.w4 211121379279802 20477963853571154 113790032507109858 22307577107517994))) (.seq (.seq (.w4 31317697084853602 266495490386369902 246084929662688086 185006946963627418) (.w4 113832539823870910 270712289344028713 111256195341034230 59744895675468406)) (.seq (.w4 93241440128403090 73538943591452102 246229352177405346 363603433858866002) (.seq (.w4 175993734598003299 261141225080555858 324470693881914894 93528975369118710) (.w4 16258961779656930 21744738945148774 41447201058521094 2855118242978))))))))
def a14 : List (Nat × Nat) := [(443,41016244522414595200783239663798607367234002878494),(2237,43847903944743219604802883864513182305703768932448),(571,190076966983667855796192941808340414450170913976762373),(1001,3658098174699009721774830959035690814609429159804389265636471115964807218732631965702),(2437,344185718522448057198579146797),(1276,57450385811886391170673214805570401194755772512462236206711535674362373062673),(2011,74607972192559360865468048800228720760),(1833,5192893611830126579112295043301510),(165,28684244580887184889292814426777272472513282498602),(103,57448535813571544862756308097925125837981158327597426247291021893702544277518),(1263,470633560570973316470154975686485533886504236904424316705422817977356821312290833),(2214,184312079201708435307936361625259997674984702025550553124041965590),(1855,34712961135622357957473955553782069794002289926216),(808,3855430128197413408523509560823689493506898856387862570063091306910339606686971600910),(664,10686156074376925396582217020456950113591420387908349223071998456599804781460245860135018080201715573519704791380583855884148448783056880577708989737563315020816388)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 73538943406246497 264805674140900714 248761647759957362 13730037864407338) (.w4 72033083392450 185006942517535026 247627654871754846 288442000272989058)) (.seq (.w4 5708975843646458 266630644448690178 246221191688166762 185004859658672978) (.w4 308437134442304446 367680315490114598 360888135299827754 358144968443897786))) (.seq (.seq (.w4 246366885615839453 340377155941539214 110973315706326254 52288153880568674) (.w4 86065146954452438 20480966085511702 272827500314429014 129411829500943466)) (.seq (.w4 52847208223771159 90846055202497698 128705852700819934 90892329276474002) (.w4 71272857542389 251999528877230318 90851960985557862 74102318470333074)))) (.seq (.seq (.seq (.w4 129417013593706166 244117675559947898 253687210704309702 272687209723534506) (.w4 93944560618506086 266072337189644226 344923495678156174 111115586683079737)) (.seq (.w4 124071110527485594 26291047702011454 29629096313818953 90005163957519174) (.w4 116077046763294538 19632890387170005 49337155024258650 28358614667788847))) (.seq (.seq (.w4 19641682179589278 23152122168282338 349384850092008906 105064016197263530) (.w4 107737968385920122 58900462347426646 130538085759649426 111263470834355790)) (.seq (.w4 357835589064133710 71709506290388410 352480748374395406 76493112059040262) (.seq (.w4 4303422026614542 118856487576339070 73546558377763802 258472190819117158) (.w4 66506342603103274 272546420692950602 287464009034997318 21603210922624154)))))) (.seq (.seq (.seq (.seq (.w4 266064722379079750 119556786303831163 255370627310750534 278734347582643370) (.w4 353026993757574 193732684180948126 340419896255257998 126173183399239769)) (.seq (.w4 136869885603284618 120263987041733026 21754110305314250 41587929956810914) (.w4 346995967959309746 112384796704055026 255516703442799922 4159880084921734))) (.seq (.seq (.w4 340412500193641770 4162053339687193 84663096600266026 13301490216405298) (.w4 87055836813135182 124766495805475822 10066271729295462 251991742063378490)) (.seq (.w4 18789835547549674 318287899466465286 255516703563648454 16399617627594122) (.seq (.w4 132128413363011654 83671278057097557 57776911609956938 302658676812482058) (.w4 20899789862931970 1759873638531118 18789049548472342 346855243310505962))))) (.seq (.seq (.seq (.w4 2466937104040902 253823666054300114 266213079097744470 122938123869290614) (.w4 279969748636864122 38351577618514210 19071113239930110 351845873942814)) (.seq (.w4 251998635524293782 244679654990489222 118860507871779614 265931380782599622) (.w4 121249273969581450 31458777991286182 56928886579112030 346847589711544370))) (.seq (.seq (.w4 132089702732995542 253825972286586950 128704560050412938 20064791323577978) (.w4 70950754657350 41589188481974282 246793706588147506 244257369479256930)) (.seq (.w4 31458872594075306 80153979026089418 358117051388725474 102248931451931598) (.seq (.w4 345304382039198318 118152907598662154 265923615312390354 46521189642083722) (.w4 363597330876924022 251998167348448863 211108418617794 14004009324184162))))))) (.seq (.seq (.seq (.seq (.seq (.w4 344880880970171122 90566762165898666 72836604740052770 358109406072866574) (.w4 118152748695619810 255235228419041490 278590813949468042 253687219298573482)) (.seq (.w4 4153175620525102 246784450933596251 112379543909629958 278590814100989918) (.w4 322929616771944030 258190664307121198 266064352794188986 363878195633266062))) (.seq (.seq (.w4 246372245688061515 266208938628157038 341786901541127466 285039029941377882) (.w4 341789557045272662 300967121012851678 122942629361946234 121529580796059338)) (.seq (.w4 162351647228633730 62279540598836262 80011076841179078 360922089997274062) (.w4 128708206463359986 266072345670255914 73546558377758002 66506359781664870)))) (.seq (.seq (.seq (.w4 4300810851524158 9218312208682571 261702018876637662 253831367080744322) (.w4 246369058871253842 23162081330702430 75367186427350702 21191478271876774)) (.seq (.w4 303219432160306614 343649694470444418 107034714909248705 284369151272494642) (.w4 343618659048694046 5982350449255130 351863048700522 288442751586075810))) (.seq (.seq (.w4 292249076234264030 96197344015879082 59181937191095994 111256693333363214) (.w4 76493112142400594 93953193531869030 130536462471987946 258749478267063602)) (.seq (.w4 246087820142255690 136171038570781526 327815731774164558 299561502988114902) (.seq (.w4 211129893463198 16396550921192054 107217878031997778 251991132228748441) (.w4 193733246835294794 246227754454289382 59182684468846707 87049935528207126)))))) (.seq (.seq (.seq (.seq (.w4 124766495805474422 247357432703323510 2048212168157454 41587938555789930) (.w4 329086981854927866 291822989674358550 20903178710748486 21745563354334846)) (.seq (.w4 303220188055666698 253831280966441978 255516699273010266 193728853082184534) (.w4 116603539961387866 85219377511860826 30332586033352366 137712188571059818))) (.seq (.seq (.w4 56656075472837502 342351592026219894 329826986516088422 633342319985178) (.w4 22026093404946438 266353911155589734 322928079069054438 253827845219487006)) (.seq (.w4 246227745880480862 292242354618568030 128852689176297558 93064286937485086) (.seq (.w4 87330439842172158 13303727853734246 342910560427385926 53136483082117106) (.w4 124069014514110138 255516703669685534 128852689176304470 129552558272217174))))) (.seq (.seq (.seq (.w4 62005817999396451 119559204389586878 107464645243242942 122938149711191726) (.w4 358117051388725478 105485992473988226 123077800552631154 121248106056192518)) (.seq (.w4 255088941874482482 258753751696612398 4296421232020830 255133102957070178) (.w4 261701366047777089 354878357968721282 264945836103375918 299253623730150234))) (.seq (.seq (.w4 246364600732294014 286084221908228950 107464082535812937 93945677496126910) (.w4 339673976236610054 352507571150786 269028511771853982 70942443900354)) (.seq (.w4 133208988373688218 96197747638213714 367680294254087474 246220367126666346) (.seq (.w4 128849326199610730 96240362362834506 74223494832037 90995473051356874) (.w4 124094986 0 0 0))))))))
def a15 : List (Nat × Nat) := [(472,12756450126458651602786583326942842710827614716690696878931985),(2544,20661506416563946127522),(1734,34230602720144548945932080016494043150),(186,5192925804921199237570084900028578),(209,79758243799347825829191404604986187829),(139,136200170602799343626554797118226335438238127101452335),(30,104500839435949274660990382693205603883577262606897453782505078801),(798,155187038351021013185956706509559961886731),(824,956047795769484951635569012993779796328335809089515878024981571559815350004580363),(2428,100346266857211234701910033),(914,104500839435949274660990382693205603883577262606928983378949816337),(1788,130217057209873413699328503650260972458199087180955665),(761,8738571648239914485565127983982262663149903400052878932541451),(2076,1066726906503831257026858994686918954379945516926425481228),(1757,177242273960796344067497177241564018685897640825032638798482665478808907243456195049256214534),(2453,1066738132663283005024899101902937886377566921086877179916),(2032,702376203740075479926627094371335548289030),(683,104500839435949274660990382693205603883577262975940426046806147089),(946,419655026201113577501678461818200166603857470120211091415658891749467654487338607379560382476)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 3036810426912457 62281292882969046 59464455842367430 26250773640186082) (.w4 264941257554208786 136167452255787862 118152748578180682 253831164955273426)) (.seq (.w4 260302292257703778 94543291961908750 37515682493176733 330663813370544134) (.w4 71709807028274154 72836604796930570 17102488993203982 193732602344309686))) (.seq (.seq (.w4 265931608181900586 246368483345630210 4296614535696130 258472139280817322) (.w4 363878805751143514 363923056673490986 362163869436416793 338548823813594394)) (.seq (.w4 155867393371603834 120542339757054774 41732438769605626 106186450332615278) (.w4 60025683474320470 59322679082026650 193595752049872290 271279027374332758)))) (.seq (.seq (.seq (.w4 4159880084921734 88141610171172138 114773249599669930 76780578793266666) (.w4 99157551648246219 98166212833512534 88183489099278394 60173498059426806)) (.seq (.w4 122796703787321966 172095042774706194 124906335642526561 52857984622332646) (.w4 266210867301125538 52284881318093667 124906782392914782 276067653716739598))) (.seq (.seq (.w4 110830774296979394 318279661806618734 59885637448574106 371484823534636450) (.w4 157138875418747746 22452777064401910 255798710992175738 159808837768125982)) (.seq (.w4 325923934867099982 31323817462278461 80012550073816038 159808837762096670) (.seq (.w4 919124221465370 118856461853991786 12455295644117427 71850029138119994) (.w4 2041001021089838 119979977998925834 251995865463856034 287457280120914514)))))) (.seq (.seq (.seq (.seq (.w4 18789423223997030 2466335582912746 70375254065618 329960856134557758) (.w4 59322649092629334 269451943876822914 322925794470209854 266213079112424550)) (.seq (.w4 159818544183574646 190323731161090570 66537459512845930 9505933191616053) (.w4 141939952508278390 176702181176972962 164743909569140398 206393556378388710))) (.seq (.seq (.w4 210901528143402758 215264532020795274 219908997989472258 46513866867546202) (.w4 10063394217727638 251991742063378938 119702111029369702 122937302475450462)) (.seq (.w4 147143752116808070 176706961270702434 263819167230133118 223286113599035550) (.w4 227789670390896146 229478485782894062 231308043068446158 253968573991687606)))) (.seq (.seq (.seq (.w4 119704339936123374 66359995952997682 102952863676042070 234539206945475014) (.w4 235101985090373258 41590923639854510 252001530474994222 40327224123660830)) (.seq (.w4 244398175689051554 193595867825773342 121248106084371750 272405734689544694) (.w4 265930470250060902 266071422468955670 239331376991641114 240880601762962090))) (.seq (.seq (.w4 271279632916223378 172056456659402870 155876713496646330 363887997045516410) (.w4 41454879735654494 21613682035465062 179230147385166970 325882449774848434)) (.seq (.w4 159808837762096522 367686543470301518 39592365009086566 54396695073718598) (.seq (.w4 190212039172621674 117871423990338850 164741654814592266 22448430719374010) (.w4 271279834711261818 75931266183929414 93944560645637770 59464928456674254))))))) (.seq (.seq (.seq (.seq (.seq (.w4 123646158110788546 260015045981278795 88597274810714546 31319483602506726) (.w4 355161404922989950 123784430128924102 298162700733975830 67487398910691554)) (.seq (.w4 117449211713590559 301952786102288906 267615987154490042 164742453865422258) (.w4 42996979914704474 492591952364066 246650039732339750 193591869376109354))) (.seq (.seq (.w4 109425233584266730 93382010129287178 105908204890557038 250875673672486306) (.w4 155871645592391098 265931608181900586 271279783360145618 155913049112520826)) (.seq (.w4 59894815794727881 88215499627104714 111115273104860565 107737543131072966) (.w4 266630919293315130 255933813551467546 159850116674297370 107745918377338261)))) (.seq (.seq (.seq (.w4 358107052704861662 290411813767154634 329820118640298606 59322678906397818) (.w4 271282845622013346 31321605433531226 326868148180461662 191757089362871382)) (.seq (.w4 362759300930538774 111114564260931514 59463386329581082 98167385369149450) (.w4 263257162445030558 109009321661105630 159812909490181502 22307577109221970))) (.seq (.seq (.w4 255939448669015394 246228557629431322 362790959247596906 338547024084536405) (.w4 263253254024793078 109009321891794338 159812909490181502 255940977534240994)) (.seq (.w4 246227754367393306 14988991381279167 191760675523592714 120404733180841238) (.seq (.w4 284363748321952171 18366798442464102 3029530454852850 70942127629434) (.w4 21603842583371966 246087012741742598 363595801759128938 86913398693337975)))))) (.seq (.seq (.seq (.seq (.w4 247351987760204782 121245438579376554 79098312983062 264938822498590910) (.w4 329818310423288666 363602811065801558 357406556104589731 21181449668857278)) (.seq (.w4 268597945465635422 341648394199965130 286049604390037522 106186935345284530) (.w4 70375268617302 329820118640304190 59322679156351166 371484823343138690))) (.seq (.seq (.w4 246227745880613850 120405819927633258 363598060795396182 338546491659821119) (.w4 88745979709693202 174690857403092342 323918236531624402 80715395813020242)) (.seq (.w4 214420072729876346 217516220168083430 219908684457908038 263818716402489090) (.w4 222441817517266614 224130620134332038 226382364115277406 227648954267538982)))) (.seq (.seq (.seq (.w4 219346344370703810 205694833769521034 276767304043135870 229901746190095266) (.w4 37795113239390254 12462339565227974 14711579490983422 88033577664846314)) (.seq (.w4 61996888792566862 235102637886610298 284221155232777890 195280461311049734) (.w4 37937890746108650 77055044075978914 119708291420985930 235954433198718978))) (.seq (.seq (.w4 286334167598963050 265227929574516242 193587741747649894 121248106005073190) (.w4 238486926185925938 274938030267374226 197250726318906046 271279783311777354)) (.seq (.w4 264944530414706242 246086463018308050 255938636838542438 246369011577853326) (.seq (.w4 363601075752340830 18226417601125695 14996975793409006 319826588929957330) (.w4 123927568346982418 286048951628139466 329820118640303374 269056703747794042))))))))
def a16 : List (Nat × Nat) := [(671,169257510907388016539009158),(2585,1557183853327472119480784097527196736471734468703034785809),(2590,554659404806737417824287588398),(1222,599233708590892289900770312271),(2264,12756554362348462916679094188783301770088476653473726751793186),(1107,104499885304223285961109536440574302844699046521466055406829944849),(626,4908840834317067623366975959482506),(2647,7012989925877638352086995993731179975005336343631257301616405149636640782),(2577,57450385808516397686586019087040883356616576409948339702532671119464350474257),(1135,470633560543366329848512668361038916457402993950296798843147641810651409329520654),(1757,322401818029364393590722998701396767557555403941306621209824676578009432281194507),(104,675193660706551635167473578499366163030170),(1871,3658096319085437964128431551015870394024216315240567098963316988487119029641834381329),(1911,1301330996263049105036454327360526094350893607096138529228983007518538484599055036093342708234539381107493832908442025996)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 371484823343144413 264945836103376414 3029530493655898 363596866699067854) (.w4 21604877390880223 193592552326110202 16263866476469726 159815456226345850)) (.seq (.w4 246230091022542918 160516880282230122 362797165585437006 147850222700931045) (.w4 54258053451678538 174727178828973578 117869907976459590 123781926058790366))) (.seq (.seq (.w4 110132249489907366 120542339549570454 271279821968182726 59464979772022342) (.w4 105625282525203394 360924533822523474 83107669944667578 99152225660116190)) (.seq (.w4 80014753410386390 31315051195731290 284369198562741630 54963025371406634) (.w4 492591952364142 266494025590440998 269447829246647654 72412777151931010)))) (.seq (.seq (.seq (.w4 59464455807764934 360925036344839118 264949392222267490 160518624038689622) (.w4 271282635062842626 322933387744058906 1588054832654438 643882171698498)) (.seq (.w4 343752632066183222 123784331215971830 260865308015798130 167552977428356622) (.w4 118856487576339070 36107285402684870 33425233121449342 158971117347865062))) (.seq (.seq (.w4 363600530461104986 376683890044741979 52003840149760502 33425232974912906) (.w4 363602819754173986 80012567435061107 80665173003530 43990955920665042)) (.seq (.w4 88886751380966870 355297499621434870 372462396469220294 94086251588029142) (.seq (.w4 97745525056014446 70018801083287714 58900470754249310 58759729176446618) (.w4 33425675633886870 193451900715204682 246080600228701730 46521859785038682)))))) (.seq (.seq (.seq (.seq (.w4 185708766062379126 367680315573342982 155913049112519642 71998519024887089) (.w4 63263711104673346 105766037177830254 244112947017223106 137152812017190186)) (.seq (.w4 255235331556707994 155874514564881450 368778509685434470 358117553676029370) (.w4 60167108162948042 371484823343138470 155910231504524670 98035113284151353))) (.seq (.seq (.w4 110973345721818602 271282437682432622 919038302720794 5703521216832362) (.w4 343469842735366214 58908700134017950 118864145788112290 272546424987786814)) (.seq (.w4 139165287797955982 333205506407861129 59461771463953262 362329933025050634) (.w4 375284044039003130 150241840941569406 136307936186140902 272546459361676574)))) (.seq (.seq (.seq (.w4 148869620483693962 5841166260175385 325599956961401642 269445574583326078) (.w4 60165781187273346 150240470820916262 120544100520626798 360922089997274062)) (.seq (.w4 155871310396598370 266072345670255914 272401014675938694 148873395764665882) (.w4 109004176290293817 60168663104554642 358107340219033530 919042610667038))) (.seq (.seq (.w4 275638023882350482 59461591075324066 269445668870496446 271279821824796990) (.w4 139306025286442562 104922939627473801 119708291330934426 193587741951593890)) (.seq (.w4 150382582598143862 150240947533318374 272546459361676574 149998492489420938) (.seq (.w4 150379842725682665 106330851166456430 149959567307506410 153338040015461738) (.w4 271275114769092742 122943758917603463 344465974362055010 102108756535222930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88034500960258210 120544100520624718 300133708385815490 244110193622977978) (.w4 46519652153099266 345162583827218550 255375970374848046 270997840069860398)) (.seq (.w4 148876174465902702 270716854870287545 142469785146559102 104217697186162218) (.w4 123781926128394898 346574434074299462 150104792940747978 118152907600233082))) (.seq (.seq (.w4 33425232974912906 4160142150009318 333904229095114026 102952674686077550) (.w4 59322666067364950 354167682649885298 269443740430568170 152215717767227610)) (.seq (.w4 127442436647359866 108343778010271878 110553645872785729 104224479126423598) (.w4 257909361211155090 333903296863608334 102952674686077550 59322666067364950)))) (.seq (.seq (.seq (.w4 354167682649885298 269443740430568170 108298130977269978 127443703689183718) (.w4 266215441122926930 36100585479278722 152207720499452754 363606414694617222)) (.seq (.w4 18366244395329363 149675661057010166 354168331209740458 108306720751157838) (.w4 2604663605240146 36105073810546306 46521258470873942 152212234616373366))) (.seq (.seq (.w4 322926709097696806 360890647855442030 59887574479866826 246366881344462466) (.w4 266205085968965150 152353014945353266 363887889509191966 88597072125864146)) (.seq (.w4 61863958524693002 335448011807035679 154182305813954786 124493464888217478) (.seq (.w4 120401619332041686 265931303473450438 66360141790911886 244538840048143322) (.w4 337111707450022754 119419463368510886 286473981622167498 121956835552209370)))))) (.seq (.seq (.seq (.seq (.w4 193451209197166066 92255526065049867 96343896893622666 256079661964790662) (.w4 96477573431365002 68929378519812858 29768918806766957 68895388192801026)) (.seq (.w4 162209797390013162 32309490786042502 23010796277399798 41869413523718482) (.w4 59469279036507294 98171856568393458 262131799322858874 109995978855095574))) (.seq (.seq (.w4 260578743501661090 266072337190030790 93101475985952098 110833716350617314) (.w4 328412726618432134 97462955044971482 156050492167359774 300379974365423609)) (.seq (.w4 250731478688268422 352206875335610 162594606254326942 283947630351557582) (.seq (.w4 266213078878847378 193451114731603242 30056354307343482 39345875723026690) (.w4 124067717479599578 22308311394880866 278738122844734078 28782076941639046))))) (.seq (.seq (.seq (.w4 353589641675370 41447196776531102 243695080952765434 283942354918413690) (.w4 143204794871915470 121529585033089034 148834599364009934 46517418654506082)) (.seq (.w4 278731826425561726 41587938599705990 243695080952765434 359198134388069754) (.w4 377533374245308782 100984282582164906 143352069256710834 322505085198993318))) (.seq (.seq (.w4 353589651902966 278738285864223902 112522196999936870 261990834013538314) (.w4 269590894795625850 22307577006982826 315613612313609514 107598570910321390)) (.seq (.w4 360085477755264238 96478741678989958 79167678378477678 322925794437039754) (.seq (.w4 97464432513719394 73546558377764966 156046369101258118 78887028061186073) (.w4 120402804652450042 22908705107938758 28818760319969453 0))))))))
def a17 : List (Nat × Nat) := [(2429,675202300952240139900304366202190216675501),(1107,1569456541761651913206749203638057443091810463379047432198),(968,42540204804989245589136926138585399375),(1067,23386858721368038431913469030092091686438212288589),(1923,3433161207932297869678428127903378983824081060886144729222),(2585,23203635747086015043091574175620739502247225049105),(1057,9087153386073633136047194891345984),(1095,129363954952752887791698077),(489,222155972263129080872615222026450955102309325695578082439770931264),(2558,1188495283796618081161595855007),(1774,265661356174476559154750971678170699674200706759376901),(1108,7012932621592404033637618931719138708743856122083992558613176801955135505),(162,320305990606166019679836275942096390365684484318568494),(204,1025079339412384627488422191134)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4722322988540249 9078476395062638 41587938557496646 363596578919351190) (.w4 101121764521188279 28786015659036662 123927357894759002 93945668716667810)) (.seq (.w4 79307848963393186 336856984510073782 107596741456765626 255659502515461358) (.w4 118152095852731502 244398386024876074 193591946687617830 352546062409102))) (.seq (.seq (.w4 110841544953005214 263251269667855990 22912845333340886 307307953017521129) (.w4 283912077632670838 144471432127258866 92397869893886494 89590434697119834)) (.seq (.w4 154186983095209382 265931303292835038 246651860875812234 40329414524738406) (.w4 96618560014977706 124063379779028626 97468448138136862 80405669696445538)))) (.seq (.seq (.seq (.w4 296750124887246442 161782809103762298 109987225714631198 93664283934270370) (.w4 59744895697882202 336858384669543350 46514420674666082 107594512368730230)) (.seq (.w4 11894063691537646 349241346516911094 246649979682233338 253547997873252778) (.w4 255659502515458386 118160226203016302 266072337144948946 156053786374249870))) (.seq (.seq (.w4 360085361658497953 35715112173641558 274369556865944633 360086461159382642) (.w4 256220399474515118 353005508578183890 310969112240660086 313776027829472334)) (.seq (.w4 123638972530492046 322925953157239122 363879750646045794 156044934676811038) (.w4 75789158337682945 12459534849477182 162209797311238134 93105663478145242))))) (.seq (.seq (.seq (.seq (.w4 269584976141289242 244257348027751926 123503049692224294 97464316414331958) (.w4 112951890061528518 230464223728314322 228353221531867154 220049636703017042)) (.seq (.w4 226242262272121142 225399143027644346 224412696414721934 223427555471988582) (.w4 222301689925801798 221598036844418850 263678575928088322 220753667750434530))) (.seq (.seq (.w4 219627789319083710 218642644081252002 217516765650294410 216250158320522870) (.w4 215265025967461986 214420626807658054 213435494454335018 212872574566077974)) (.seq (.w4 24847315893556746 57774248674263750 56231797302304530 235672326978734318) (.w4 237504323672809714 20759409015070890 239468545225202294 44975181906517966)))) (.seq (.seq (.seq (.w4 124063770468356382 240880601762962090 79172037826124898 58901896701479510) (.w4 243554455116915830 98166212818962322 98447705012898054 256079387205246146)) (.seq (.w4 278731826434480670 45529120816569734 38070759763281498 494103814144018) (.w4 266071753195586722 209494179032796598 204568225201985310 201471884490118814))) (.seq (.seq (.w4 203442106244732478 363601754534517518 103241893494167223 358388394291171202) (.w4 255653274830839954 123499390265793650 49479326923134687 56228425796881542)) (.seq (.w4 119275977287738518 376965747055989358 255655933393439546 73538943381478510) (.seq (.w4 244679560492817902 123503049694190434 121396371418753118 90432578760412482) (.w4 215405329643018266 220049580860446674 263959595624896406 222582701034641226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 224834436425520902 226663950761662150 227930540913661582 229619343530464870) (.w4 229900762674697774 12465680902854154 265931286263041418 246790644292984206)) (.seq (.w4 256077763724777814 119416928365422686 146721591447986126 197671852047536138) (.w4 103236928633771490 96340778750774070 255653274970564554 265925728551505290))) (.seq (.seq (.w4 244398085516107146 195415233319344994 269590113041454494 223989616376878502) (.w4 26956495914772574 15270444920146422 162632057042831934 119285078347418762)) (.seq (.w4 101131389464939398 205980273008119110 196968143124371126 196125852791544030) (.w4 262125674452166278 123500927994502418 124066549276025762 266210978858866878)))) (.seq (.seq (.seq (.w4 66359617779338226 106752402221893742 244680355023752270 98166212818962322) (.w4 58901832474500290 118152095807644790 278731826385329262 194716278883949958)) (.seq (.w4 243552174527157654 38773571042476650 32300415372822106 70851966992402) (.w4 41728680376206486 318982782225416602 251991742063378602 244257369478335930))) (.seq (.seq (.w4 233701701358128434 235249908222597638 236798643325967206 367677777345190450) (.w4 239331376991640970 240880601762962090 18657416513955934 283243453133160970)) (.seq (.w4 110691540092919066 326725848369931742 124065140575379674 244257348003368378) (.seq (.w4 17810823729978146 353589667496478 71659396596894 41447196776531094) (.w4 90567311884587523 26956290772505190 15270444847402354 15837904634979398)))))) (.seq (.seq (.seq (.seq (.w4 92678275417284827 90427532218015694 140114140438528398 244258142596829054) (.w4 15838871102364458 199923681919799167 326722506753376446 198375629625955946)) (.seq (.w4 195982954935162354 358396271353599478 363601320801148002 175150568404194807) (.w4 103794325116488838 377249923621922526 359095960010298870 204145931128348890))) (.seq (.seq (.w4 209071880663668434 213997843084154714 218079359099541466 264100650940045398) (.w4 224694231512193190 227931301122218258 231449837118101858 234968385999673806)) (.seq (.w4 238346184507464234 123500399692163222 118860121200990894 235954523365903814) (.w4 269872249475243402 244679586239028722 84375120064088074 228213742347159210)))) (.seq (.seq (.seq (.w4 256220128995122018 244255844719334834 193451110366911982 97462955096089354) (.w4 322929981962390814 103766009408979394 124486683181386554 295904832341344610)) (.seq (.w4 14008441794669002 256079662021289030 295937044345332358 207945946223154901) (.w4 219345747380344590 211183320837723990 217938488470214682 214701642197440554))) (.seq (.seq (.w4 216671911201413098 219064379786074038 221175373394024302 221878983567284010) (.w4 223708506452858606 225819500060808870 227367569484748410 228634146751583822)) (.seq (.w4 230885899322201626 37794030939215346 198516208163296726 358398427427179186) (.seq (.w4 118856457502400658 197251391945641354 228213961546467370 363595428050181230) (.w4 286473247135147491 14008725262502262 96339773891224646 297768427272866694))))))))
def a18 : List (Nat × Nat) := [(162,191584050508059074145430510995306092396337369661079586),(253,40214035512632133234857980425019736202),(163,2698718240108400145954215963134836136727535750),(1108,104500839435941041017139240081893261286010607442442028474211483665),(1502,31583698787296645060807844918725505732921042467933701774795376371060529878611554908487697),(1152,919006312786165381268851941824032452551886748323873971109294106095605817253347333),(1405,50207038227273082429475906926229257333984267299493541130400958951483359690490993048810158801817638965600227229702),(1698,144749768029402190506707150719947677350163451821366955857554482806265915574998583045558812650837716546168159846400660215270971301808218796635608748113937),(2102,715433744624861331779571182194743589650842200697949489198860946016632080224431108713131186021073845661833088577638282479393772281864),(2424,15172460934434599137551260429765428130709532224177785785662444940118199368716750031619115145434407350873676940901919185841388213906221275423998877708),(2115,48011696007136363977905542760005983747191958271852048244229621383975126266923136609336863626840498033452200899363058433907536338399441174536)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 12599645469873653 202600644990674402 206820012128016018 211323757788862226) (.w4 215686757371418526 220331227634931734 222723850879178898 262130407711774938)) (.seq (.w4 196125852831128854 204285414301443718 211460518017443546 228072042905803030) (.w4 231590578901555558 38076622690392534 21744124499001546 351863048313350))) (.seq (.seq (.w4 41870663540611610 40327232720667806 194435804671450106 112522196954584726) (.w4 246791692077303818 244398111262579554 60031971451411230 269872365406324378)) (.seq (.w4 315606813468204526 110840262023257282 96478565579557850 69737317474961474) (.w4 236792621688358682 107603944042734710 364018602647948730 238486926185925938)))) (.seq (.seq (.seq (.w4 274938030267374226 256220412544621246 97468512701713802 73546558377764966) (.w4 156015630020320646 143763621484862123 187959621111844262 96061137722738394)) (.seq (.w4 301109057093540499 246790644050232142 101121764483177083 239331376924236387) (.w4 255653433769791478 283942355114495370 321515224068334378 92397869828866634))) (.seq (.seq (.w4 120130108637644886 78887113960531994 120402804806197498 118152095977774178) (.w4 21747689539570982 353589661204986 41447196776531102 308432113688058874)) (.seq (.w4 146624374631631858 296754660057745645 265928550294815610 38774408664390498) (.w4 266071911913422858 339222198544702310 175156993507141190 308710444631926474))))) (.seq (.seq (.seq (.seq (.w4 358671501351782974 359096110334152590 346996440261927722 123927358096343158) (.w4 124063452801076662 97464432513850466 253546700681317662 21755394518752098)) (.seq (.w4 57211178456121682 318982795110712214 251991742063378602 244400061179698570) (.w4 118860933027011358 32345534097857774 140109514823763793 162622548203471246))) (.seq (.seq (.w4 267481262777634826 162200082074379910 32301695341109830 66641423408634466) (.w4 106893517664750766 59744895697880762 105485167805795002 336856984510073774)) (.seq (.w4 315613363456515694 255653433853807602 118152095852731502 40328757282941138) (.w4 253550037916788422 41306455318668250 352026554073706 246791305701426334)))) (.seq (.seq (.seq (.w4 193591869376111166 118857570135251626 18367155198002071 244395693127967838) (.w4 119284798087600938 39340502431237994 230183216905263546 227086884783593842)) (.seq (.w4 234123690486339870 235531005241923818 237079061780437166 238908623361219910) (.w4 240597408798677090 241582498203768870 242426867300112358 242567531805087662))) (.seq (.seq (.w4 168258073593583466 228215249996551994 67353291884439646 286581661974333962) (.w4 178807913245378410 359101698188055042 239613736718899826 308285594987210374)) (.seq (.w4 204990441962149666 201471884490118814 198094081687230014 195982946345096686) (.seq (.w4 355719948382442926 123786478891244674 110699528797755054 110833458869380826) (.w4 63967028915931202 80151797117557098 271842827757619426 263250170193059550))))))) (.seq (.seq (.seq (.seq (.seq (.w4 19079664245611110 21744124499001850 122794728078376970 124063723434613754) (.w4 256079662171364030 197254810642090706 156015625725216810 244259323650968870)) (.seq (.w4 194295629832592162 246790365105034634 256220721705194878 258993150053263462) (.w4 58901630418887302 23020125203138194 255653433685642250 73538943381478510))) (.seq (.seq (.w4 274235369427868263 104641705168544522 124060798504601226 118152095977643106) (.w4 30614789974100010 115058134748178406 311104021318278302 111253570900397130)) (.seq (.w4 494713753242830 274368878212613794 248756708369047154 100278589399704298) (.w4 258327407570520742 256220399659716038 253540829502573266 171460715833400162)))) (.seq (.seq (.seq (.w4 55383214872528490 19492522242543494 30611604465722194 318177514665872710) (.w4 48770734531879773 169951480252797674 98731052573198874 286613842864572226)) (.seq (.w4 143765382381642642 257765947732075346 311102792957631638 274369337774902346) (.w4 263111739065704050 110840262051308298 58900591004289950 165303449630745302))) (.seq (.seq (.w4 97468525617155526 237783513575001374 322929904530031246 64392461621766238) (.w4 12465238616113550 16538839006122486 115054196042311654 318985320666176670)) (.seq (.w4 42998332895077002 115337766946668718 492583421807374 37086134271019630) (.seq (.w4 105491116521620522 314485509182262186 95915658573842302 118860692442916858) (.w4 256220399659716038 265925728477842130 244679581943929894 266210867181460322)))))) (.seq (.seq (.seq (.seq (.w4 215787067545685434 91413261596295922 168117623874062862 275501057360332334) (.w4 242989916038830090 219768299179415630 242145594187127510 221739281165916890)) (.seq (.w4 223568838411229890 225679849198918302 227227910033054314 228494500184791606) (.w4 230324044585310738 232575788566125026 234968385999669290 238064700940556842))) (.seq (.seq (.w4 241161028766997126 275360294273751762 228353569425136042 225397991972477254) (.w4 221597959524391146 218642390662061382 222899798464862246 48767303095882345)) (.seq (.w4 165723523211399790 65376267832986138 286613842864580350 143343169916576658) (.w4 215264789735998558 210901596867336142 209211213661804366 256079387205246050)))) (.seq (.seq (.seq (.w4 103801716879858206 56929616683436074 16537215414632982 206116376229779258) (.w4 202175593407518402 198797790604629598 196405175990556158 256781515569960386)) (.seq (.w4 84375901932559518 110699528723962606 52571411223747226 98454254988631670) (.w4 259036979027187106 310965414208674154 104641705166448346 63967028915931202))) (.seq (.seq (.w4 349532210584028810 4160979597853894 237776688878129754 194289088484672798) (.w4 244398115559381862 193590336034642718 156014835439706686 124063723332771214)) (.seq (.w4 256079662171364030 367680294292228818 156053786330469862 57777045015041193) (.seq (.w4 123928552226881890 80020427196404910 67069352584226762 96336999075876162) (.w4 66641423410987010 62138549712391258 243553682037350418 57907974))))))))
def a19 : List (Nat × Nat) := [(1694,272406735899740034972967381425742524617788841009586181),(1688,23386724908729073906483140109061570547190126960736),(2190,224513874772188126125530550740337614010025521665097733),(1152,392143728046820427189929800010231701769929452373254149),(1689,22107899822968013731983132814934899701327078670432),(163,22107899822968013731983132815045580165769335980128),(305,3855430128197772306075586217539123317283841600183836898647994056030733433923313057809),(1108,12756450126457646608537504892809235996827466728813724178825233),(441,233826784863081205853665748670336487876733492442899346354109718004343438505292097025951422452153130358248132723022750943275307767987391911343754858685669381)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59745930755380161 269590890429613714 104782266371877294 100278589426049766) (.w4 121952660874143738 158824499839437522 107597583219104866 90005155429328990)) (.seq (.w4 90044610156890934 268597503021745725 115802864837403806 291688449742800461) (.w4 248332498654798250 124765379035335898 145883359654251006 261850096490844446))) (.seq (.seq (.w4 148839688774421954 118152095852726498 107597583124334634 246790712987950578) (.w4 260583261791917434 98166212818962322 115801623585299650 96345756599519057)) (.seq (.w4 12464220912553898 256220399469661510 103269900983012746 16265438462288713) (.w4 103235399793578946 36663496582561930 322925794136490518 244398102513257866)))) (.seq (.seq (.seq (.w4 255654756481833770 121530465741343607 186267657176024130 123077873586342710) (.w4 121956835741214666 16265042496953842 119568009183429498 251998051620692114)) (.seq (.w4 41308186120625006 103230949888164934 109996141938023702 158825977313692978) (.w4 269731623543049658 315609721299213066 59463798654311662 73544827637140198))) (.seq (.seq (.w4 322929981834332882 363603103129993850 90567311884585847 121105431379907394) (.w4 12455506398351410 81804102271426 288871896337423818 158830070602734902)) (.seq (.w4 246649915371100958 363603103105487402 31314587528764887 12459719804392386) (.seq (.w4 5982466423062666 326722566695747594 248340551960831222 106619803738119638) (.w4 121956852758547894 243413717666435490 246790652859325214 73544827689833850)))))) (.seq (.seq (.seq (.seq (.w4 163608011266137198 18657416448416866 346988893884981014 36663496852833294) (.w4 288871823074984470 121956848463584566 246649915370969886 288909975290190694)) (.seq (.w4 177963509670683617 290983710145325538 71418899531342 303227133037323334) (.w4 123927353847520146 80154992649243722 115761693056633718 244679654794397706))) (.seq (.seq (.w4 59469017202891550 259036978873570682 106752767312601734 61996888787454878) (.w4 58901054882514878 123641167111856850 118863917882219758 121956848653635014)) (.seq (.w4 73546558377757394 255654408716620546 80265511807078 368667221654176494) (.w4 186128148049758734 93671873368361050 105203095815130202 173469977745230762)))) (.seq (.seq (.seq (.w4 89589042938185166 100278546552919214 275784173034212774 80014998130468738) (.w4 256081714977113818 79308506246093938 312790873993447494 73538943406246898)) (.seq (.w4 74563486355102758 272259877520214669 97468512734750714 323205379339750495) (.w4 31314587255513822 93944496149566402 145878145763052470 22310291592258314))) (.seq (.seq (.w4 123641167092060822 97468525679811822 255654494536535326 284225264456801318) (.w4 18789573839488014 315150160753131682 79751143293398 351773435924516250)) (.seq (.w4 124626823535856838 111256014747411082 59745196350835918 105068904056555154) (.seq (.w4 102529319807421346 122804447353178914 118152095852727750 237781095550226850) (.w4 253539287611546722 308111680245539802 41315835423032414 2745315292413954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 21577403858881830 118722695345668102 359241099843670922 121388860463715266) (.w4 286621672856291150 307445495108011958 171209398818249838 120549460740346274)) (.seq (.w4 342914469095968819 46239920734151422 18094736976740822 264805678471120378) (.w4 36527286187793318 36663780329331562 70542707852166 145882062507934618))) (.seq (.seq (.w4 257487101352151942 110699528695254462 274235369213986474 259036978873835134) (.w4 104641704946377350 58900453559961534 69885738856949446 167410921112801834)) (.seq (.w4 118432870857638542 171212001544051750 124063723153592658 121956848590988250) (.w4 367680294292228818 57782576904180051 12319196853501974 10776075163076942)))) (.seq (.seq (.seq (.w4 361212940795053518 121388864783323322 81278474487533762 153062878687856702) (.w4 294072813833488434 336866003958045850 312518250910129774 322925953295917834)) (.seq (.w4 118152843302083694 142507781645081838 80019057047048478 354771825679993554) (.w4 297031075534802037 120404673181853570 81318885848977362 7951897879183549))) (.seq (.seq (.w4 122656374040104814 8657835974790030 642821323817162 41589205657649162) (.w4 329680562446730906 259034801461468006 354737139675108730 262128277331191954)) (.seq (.w4 118152095813673890 266213079107440770 74382178824162290 328412726624193438) (.seq (.w4 152215408650030522 41281064545492066 308154130524602370 153056367269314638) (.w4 122937277811592522 124069727740437862 266068759459466634 322932189392341918)))))) (.seq (.seq (.seq (.seq (.w4 255654228321836142 150803927827522103 152913044498098666 142497087193818318) (.w4 307725694738303802 359091871330405706 311382356564182618 102952906636853258)) (.seq (.w4 40323105093387422 329680562303736826 244257369481091942 269872365406330050) (.w4 22316295986290226 104641872681570474 332080126135437150 118860761163172850))) (.seq (.seq (.w4 118152095977645018 265924903737954434 363603103115845002 80012571730027427) (.w4 92649856724568786 119700929778617726 5559597054755406 6122572535104110)) (.seq (.w4 16540423750483982 329682134273170334 244257369479256930 272121837242229378) (.seq (.w4 124063723376158482 152215709000863006 312553873453286010 150945304984102885) (.w4 18798829218104166 70869110164602 148699217704724002 22310639511209258))))) (.seq (.seq (.seq (.w4 336443636002564190 336479246567153034 142501313380820965 2471657358558034) (.w4 246934405419178918 18789423261361486 16538242185494530 80154567632690138)) (.seq (.w4 274369548274960326 269451514320985714 46518277644422598 363595982060068238) (.w4 18790192044215355 246652509616544670 108161430680573306 22316428994485406))) (.seq (.seq (.w4 109286046576611498 100283958101084762 322931961967087010 367679662706728050) (.w4 152215709137175850 363606406042030418 59182534143157155 322925953336280618)) (.seq (.w4 193592152726375122 107601611797503374 38318262693725914 349107897702223170) (.seq (.w4 61011623297484534 79167257468798610 267481829491935422 325596344799009722) (.w4 73713739981195310 0 0 0))))))))
def a20 : List (Nat × Nat) := [(639,5664737771113667393017026681480353310411702344),(2052,3673295654601238222152870219723266477281646472626393517757214491756394653379421413381),(791,4888630234908281802179153151385734),(870,386136041641065461248788687556102787236870285949018124),(2184,385394976359590168213666846028812609979818998640232995368338425674156778002292753),(230,25812876846780109459942965088323849679994566937961964933234698),(1108,1557183853327349439518738390235502441018977868320816218129),(2189,675202300952210427223409282348915799474349),(2390,85405434332473129323130025846382108706),(2280,1557183853327349439518738126544370552918696272608163512337),(577,14263052644368365213785229332179690524698388959715412041859102),(523,81781987005613084317160561582056774024080710806418524230563938824691025746961921303143038461885787213193441557006987427067267108940301883956629272836656811177618227205)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 61715830404352045 118152095849844062 253543178782965878 107601268285836582) (.w4 375277743448197802 353026989949266 266067995099202718 152215717767224166)) (.seq (.w4 92220488972046466 123508091842005430 256220399474510902 270262108922251986) (.w4 308709692961130882 66643442350491878 60590750868245094 60027405733921122))) (.seq (.seq (.w4 105484553688778402 312796320019844014 304208687543952006 73680655757420510) (.w4 41587938566668458 251998356567563886 260579232918873258 256081714980523314)) (.seq (.w4 148692762163223666 253546705047978102 193591946685651746 73719061475958158) (.w4 100285109205803669 121956835583532206 109432800243059410 278028705745144910)))) (.seq (.seq (.seq (.w4 105099325343998678 359096372647628993 493167492670798 248755316736724206) (.w4 258327407525308842 265927089963208134 266210867181329446 363595982156402918)) (.seq (.w4 274235369202158519 30615073480216006 122937277850132254 349099844786523466) (.w4 314485951721186662 110833914111395614 278028705745144734 302241923221627606))) (.seq (.seq (.w4 322925373364175482 148692762163223666 266068815246590070 246649906780904486) (.w4 152215717767224166 286579931153898594 313776281189943230 30614151216828370)) (.seq (.w4 327577956692462970 70942435246602 344745701417756370 108161340526232186) (.seq (.w4 105486525047053470 244679650665760814 320957750149323554 46521855489940878) (.w4 150523281570726006 255659502742344018 278277961234196582 30049049467093650)))))) (.seq (.seq (.seq (.seq (.w4 294075128986011710 80012936568577178 257662958758202878 28087344536027965) (.w4 135882962031281770 121950539285866654 154181764760276254 26538690206866530)) (.seq (.w4 125045260562792474 14013368378262114 106471855155774078 16818398605676306) (.w4 253683044460336514 154181764760280150 79269019622498 41310260348781662))) (.seq (.seq (.w4 296752684344609006 31603093295801498 261850096605269502 124062538012101694) (.w4 128567301328407946 266072337119772790 132929841369259406 251966364513672290)) (.seq (.w4 193725159393395866 22317850618036838 132930597506322038 123078642355210766) (.w4 370071066085626374 93944693799717974 95210716961506954 272266178221902466)))) (.seq (.seq (.seq (.w4 118860761163172850 253823665964649926 255235177051659354 73539338471018054) (.w4 135186481743728166 118298098037267554 349383441306552414 76492678435769946)) (.seq (.w4 59746544981707374 26538690015497306 74184834220058 327294450201077910) (.w4 129271048829862286 16818398605676306 253683044460336514 93944307200760918))) (.seq (.seq (.w4 126032862634904674 291645295223181598 124764700439150594 251992927482479766) (.w4 266071748942308506 291724725284182886 340522215354076949 129271525563893114)) (.seq (.w4 46517345640058310 154181764710993246 265927407947817202 363603103096177122) (.seq (.w4 326723816796229395 135744973294207374 246649979839513058 126032454716693290) (.w4 121952819784257822 131098389893549638 126073407126183310 56374029511231093))))))) (.seq (.seq (.seq (.seq (.seq (.w4 46517169481909194 212414065214074 775845093507686 58161802138026614) (.w4 296754956401713030 193732679881139538 18930951027492710 21603880920088598)) (.seq (.w4 126034395835213790 132935601139420850 121529580795661738 72836604796930038) (.w4 115337925880121102 59183517688858782 124063723375232798 255375918704298706))) (.seq (.seq (.w4 46517663595043926 265927373408767630 274653334089440650 272266268583468658) (.w4 253687141989165266 363884578251542866 87892925024413790 283764330757556382)) (.seq (.w4 59182040213563170 93945802124101790 255375918678479366 258753670092102698) (.w4 18232976018021471 28640656579568734 52284889624674310 132927513396979678)))) (.seq (.seq (.seq (.w4 130256692284562526 258468174889290754 127441921269767738 367680315573472910) (.w4 156053795090015194 23855367249134269 48765739456463170 25509016744690530)) (.seq (.w4 14004885477458650 176136649616458622 925756871999646 361632967136576266) (.w4 11339003900924462 257342141869002062 376686698912877866 71153651709970466))) (.seq (.seq (.w4 331369120345950342 4156405321501194 80012936574735110 79174477364668522) (.w4 186973337604523966 273810451112070422 256079812488404590 68189114902062042)) (.seq (.w4 74803785444952074 98306963180685662 193451900514797218 54643613940911878) (.seq (.w4 173610019188311574 49338288750921286 262410422514813618 61863959544143130) (.w4 256220412530599638 107601762121485706 96477964261199198 72413034968059358)))))) (.seq (.seq (.seq (.seq (.w4 135327317823784602 255653231921923534 71997797421976247 269443731840370698) (.w4 40322327681206271 211121572217850 49330214151063134 96478312192873358)) (.seq (.w4 31315686806464214 59463798660469702 315605628220546670 152354234897079786) (.w4 171349311563174310 118863918091672974 322932189392348382 135324762501483962))) (.seq (.seq (.w4 186973337604525534 74848255719050518 81145949091072429 39347378823832334) (.w4 76780153303142454 176134643943942018 31315051084583878 252001994188721534)) (.seq (.w4 246649979874911814 117873356830738510 46518591183326474 107601929730986758) (.seq (.w4 332079743903010142 322932189392341194 135324762501483962 106583104523541602) (.w4 257341854089676890 76783116859416738 124062855584229250 107601762218220642))))) (.seq (.seq (.seq (.w4 71962858945056094 315615094328467054 322926623331521914 260576879324631274) (.w4 332074233724472762 171353327382893726 110275666948434183 78463965353287374)) (.seq (.w4 72975130106471366 315896109832801606 69737695469702222 58901054882514714) (.w4 322925953155671158 152352052972428398 255654408694731934 120412026026134970))) (.seq (.seq (.w4 173574148984473826 376686363943961442 87758961613802826 88605108818216586) (.w4 31319466476504954 52153798928698750 117449031241897154 152356146138385886)) (.seq (.w4 61717063031656198 375277743321974922 41587938599698770 266210867181460474) (.seq (.w4 158966766399069578 122233872718339170 99153213659882330 59182792044383314) (.w4 355857155299411594 296585082 0 0))))))))
def a21 : List (Nat × Nat) := [(2548,371195844599091046312130138406983321056232034834522176),(2209,348489191507642097587504558299436339708038),(746,190087472831434954474987019285617148745031716051239046),(455,18300323175131472781520),(918,371922300004321572527601348362932249131434308530667560),(2072,104497373991455396173611226943077447327217202437150651237347336197),(551,90060267896242332568712598654832296074),(1108,23203847606887660019378926472651326521135677554705),(80,167634970559952655005778343901991712888498729437569036),(511,20280766261921812928014068079556867655821763330078),(2518,3040836358957839221517175076483584729164512813057867767872),(2244,1557191336215732573743507342423471978039726428846689599505),(370,12907278363783613730323434625449712922281847925661563263246366),(2262,2269746996362651698113570268622057134314682332824862264967700188747297872434241385342773372239877)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 124063723169325913 80012936574737518 291682899867829978 86209963635872166) (.w4 70166079789270970 59463412130580258 79307999271388818 72974425757918150)) (.seq (.w4 57778445146197318 31315704270883054 5982934837040070 122801148767698954) (.w4 61715736071183206 80018902364400042 256081715207409094 135323946361097610))) (.seq (.seq (.w4 266069450901749878 255654408741657998 339503647528134758 1805499026186334) (.w4 70942390036217 119708729437388850 98315810823677818 59463394919516170)) (.seq (.w4 59041195538718318 315604318002808470 322928070783737322 90424517268537462) (.w4 335027765412079710 98166212847405066 272018680894266562 274088300884338965)))) (.seq (.seq (.seq (.w4 330249911721991782 333199656804228586 40322559576965290 59046907897256954) (.w4 4156607213931018 364022742774521226 328412726585920818 59078690521162714)) (.seq (.w4 218637496294393 359095131090134558 266213078903096186 59014670978056826) (.w4 343334538366624990 171353559430008250 359657351040632463 12456468294346990))) (.seq (.seq (.w4 336690233554963786 61575359168056742 176143942601605390 187116196953531818) (.w4 124908105175337206 152350386396795302 119700981443269574 80159071738243166)) (.seq (.w4 85113592476674018 163750513765321281 176133926866452878 85115847408028018) (.seq (.w4 92678301185023493 12459723830665346 84374587512000430 63967316695648330) (.w4 58900444966094506 299429226418210834 333199656577738678 10063273766880858)))))) (.seq (.seq (.seq (.seq (.w4 353520925868202 274093948960048286 122794689353162346 244538913177413254) (.w4 375278567913104554 59047113858946430 22317369642912266 260579233112855194)) (.seq (.w4 256081715207408946 158967642513022066 171349311563173638 185711240063294854) (.w4 315931581861663058 361063995695499417 71427112277187806 72270686933420026))) (.seq (.seq (.w4 88039796614171226 74381572979886242 121253568987727498 163714870888434186) (.w4 347561275590379614 65094741584841274 353043359014260114 80012571484824802)) (.seq (.w4 152352117269009050 76070457292559110 256221095198788690 79454685470727806) (.w4 135327317823784602 7918329820814434 64391710933843994 152350523833519418)))) (.seq (.seq (.seq (.w4 141195137529484038 119699469381861402 351906007285994 14145386974747554) (.w4 31462519016330126 2466335597076458 21605049171771858 5700441686081946)) (.seq (.w4 318287899466465286 46513866716548402 72272447877223174 193451496991688338) (.w4 274657332604118562 255654296962533898 82125621237229662 99298555452656030))) (.seq (.seq (.w4 301533824982391718 72983883277999006 186980458765944866 37085588805457094) (.w4 117871376916088634 220170877340938 353043359014256642 5700046828938470)) (.seq (.w4 60449193038514646 4159570715021978 266072337236034858 110975257037842538) (.seq (.w4 343477659578467986 274232663517630886 99714935301545590 82825964014995098) (.w4 269443714659978350 282253682261693818 363603103100117978 336434703245150515))))))) (.seq (.seq (.seq (.seq (.seq (.w4 146020854644147654 158965645575129566 360255545446958378 30620670889631861) (.w4 71429985610836434 360221404881161402 120401602042603498 14433248351553842)) (.seq (.w4 152352052818020226 118863918008567082 256221095198787590 185711239963551266) (.w4 88041154031592166 269443731840370850 363603103100114298 187112086688924059))) (.seq (.seq (.w4 124908105073757562 332221615324209402 124065209218306334 266209810709548426) (.w4 255655083134099058 122232464229902430 187121986583989514 1629242271924474)) (.seq (.w4 774114207933998 34129500224290822 343329178339182042 296323737378039010) (.w4 79448685159453638 269451514320979610 158967642579609122 265928713413394550)))) (.seq (.seq (.seq (.w4 122799126047301002 282257530544524370 256220399485002714 318005822413318238) (.w4 119699461137572210 352206873369378 363602828327846950 187114053775820827)) (.seq (.w4 59321532407023258 286481188694329014 67633749873723386 152352052846725642) (.w4 118863918008565878 278450926833043462 6132141931175026 10063875026649634))) (.seq (.seq (.w4 246650039732207626 135328950118976930 363603103147040134 352203937955486475) (.w4 108443940751614926 167551658679009694 16969825975215190 243551658909180146)) (.seq (.w4 248754655277285998 314344707401655450 278450926815611986 124068709782719906) (.seq (.w4 256220412544624850 4155885665586570 266072337236034858 363884578096092318) (.w4 163721498298622738 71565174201057918 92967283930893714 87752669508741174)))))) (.seq (.seq (.seq (.seq (.w4 58900444970944514 76633965517408462 80012571484817114 90427622392664730) (.w4 258331461826185082 311525988963354423 187114221056894870 18376496469708222)) (.seq (.w4 64954025241280982 19210974537123866 37365818191052974 330251969187742762) (.w4 124063723325689250 121956852886348762 265923611074957546 244398102555073574))) (.seq (.seq (.w4 266210867181329194 363599001518412958 61715727530100535 88637235255904726) (.w4 31465864900449165 353612124599421494 355714004074957826 74945292012552354)) (.seq (.w4 119700100974060582 366413295796291558 260864968692407918 266072040839258858) (.seq (.w4 349244726718564874 72412124364086310 335029321316502566 88594929953480118) (.w4 246652024027154634 193591946685389602 46518591070870926 59464730771657478))))) (.seq (.seq (.seq (.w4 255653777509261022 355718950790080606 80722456597171202 10063913734186238) (.w4 41587938597601450 266068871153392634 122234183094049830 22316115595828658)) (.seq (.w4 4159287359118114 246650477827396006 185711231473489278 135327000032249490) (.w4 363605156206943330 117448735004985591 18763495804833222 187120758168944642))) (.seq (.seq (.w4 59182577066124594 271842363890666210 22316115460426606 88034823069437278) (.w4 59464004835936190 64959926764504714 158970808091093202 171349311563173638)) (.seq (.w4 244257648718454150 246790712989129506 185711240078366078 363606406042030418) (.seq (.w4 113366308476717935 112099743895980134 93944096770952666 58482132329891474) (.w4 111573030579276890 0 0 0))))))))
def a22 : List (Nat × Nat) := [(2382,104500789182319573962197858646736106096243918921339692580281475077),(12,699643477884767074228542042541784643518475),(1932,190087472641854116301296021194523221124712921347899422),(2439,26919443062946578594583726487387783185),(2244,23203959110613652672494634151242689762943207456785),(518,2230337244594263879225124607787036575894028293),(2005,23203635732110433738631956242328366892919084531729),(461,12103625425724211059401720784937685403500265431492343909040145),(629,71118586389866581422316923917276086316),(2380,11034257294892063888153345070211206),(731,23203635732112593977573443096327578919954213486609),(792,7953721614145530275159732440522221658971426142130935116195070108872184221435012055080)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 356840928906337 16960007965445190 274657577524731514 375284104358858206) (.w4 258327407552046250 46513866729000390 296750223349062694 246790712909307274)) (.seq (.w4 80017377718637950 340279158861533850 163748512555930817 158966779415700566) (.w4 163794348281103658 66789771789411637 257068186236978906 145983545129903606))) (.seq (.seq (.w4 163758459725612906 314485951721177570 152352052972430298 296750223349062694) (.w4 246790712909307274 185711231473489278 152394611802837658 122231739261067657)) (.seq (.w4 274377906423794758 187115140323679858 109426921551105290 110834240374245386) (.w4 278028705745144010 108448618186482390 367680474498009314 121956852886348762)))) (.seq (.seq (.seq (.w4 46513866729001382 246650186020494726 185711240078366078 171351034007061370) (.w4 363606406042030418 124906034945499923 58345651403826510 302233758639784470)) (.seq (.w4 22317369811476842 102954908042208018 244257369481091942 266072345929258366) (.w4 158963119842205062 255654408728286366 363606521883600998 251990487971440743))) (.seq (.seq (.w4 155874359751410730 149533708308257622 122804683826204954 265931286165527738) (.w4 364204531787439498 80014216462280641 118153036458822154 371487713885720731)) (.seq (.w4 367860888848246998 16821903267929081 149536023191028458 128989930424569478) (.seq (.w4 266072337305770834 266212477744776118 363603103101685582 41870659382447751) (.w4 363602815445969166 122943423940176143 104924751910341130 105908204890557038)))))) (.seq (.seq (.seq (.seq (.w4 16407202535122962 2604663711138426 266072345670260098 73542856039538054) (.w4 137012151957130834 118152748916739646 272546459347396818 18649093012957278)) (.seq (.w4 45529138236951998 169096103011484190 179795820087936158 123647184398785530) (.w4 246788440867015622 193591873671338842 322925953292770702 308433951942315294))) (.seq (.seq (.w4 370491934432072479 180503965743523454 123647184452128942 189787739534465878) (.w4 308431460783821098 124067898135878702 367680294292235226 331084947831433431)) (.seq (.w4 251994250367149434 274235369379793990 178957313662845406 148837764702085322) (.w4 322925953119493646 73540579677113630 246227745875762566 343470860388345106)))) (.seq (.seq (.seq (.w4 93947962409292214 111115449041618606 94084821349633062 193451900514010762) (.w4 363599452424706906 212191020092019 146868582385913258 136026409935119562)) (.seq (.w4 343469919821700486 185570502475717466 285074079113914462 178956957066002966) (.w4 369789165886318722 94088149914681810 104921878547991274 59463412108953322))) (.seq (.seq (.w4 2604663644554910 193454159863032026 322927830175122434 4156624594341150) (.w4 265928159387783954 364023202563169674 118863913896578842 52435105354721374)) (.seq (.w4 365885367331489235 189082016076726581 154182400300099742 110273283421183258) (.seq (.w4 118152907562493786 324015325428910802 176557625278792078 12459590954592210) (.w4 124062855852789838 317831938364737578 178948212825588562 168393085879790042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 5981925265574114 41447201058259282 112522197007664286 244679655037929482) (.w4 60031992926903078 269872365406324378 315606813468204526 110834322184019138)) (.seq (.w4 66359995747208154 328412726594701910 260579232918873310 367965978111575030) (.w4 322925953155672170 159530094479084830 153195000355160182 363888001213341066))) (.seq (.seq (.w4 9077930933790939 122934206982458746 41598787910438990 251992893335602730) (.w4 123639689657657770 61715736134753518 124065235014589030 159530094246699994)) (.seq (.w4 244398386160404522 185565352891194150 186414927437568858 336856975919714995) (.w4 118152521248481598 355897742904985642 311103995764478465 59464971198859038)))) (.seq (.seq (.seq (.w4 299427491184182922 251994220297922254 73538943406254506 266210867181460874) (.w4 121249020653411438 274234948276520826 352424940772982 43001073286848902)) (.seq (.w4 244395517017131806 185569909851364138 120409045398920026 186408218631275130) (.w4 56929616765233246 189081376366461462 110832728727162302 299427035972174786))) (.seq (.seq (.w4 349522057032311034 274235369120532710 90434696335793710 118158976392300410) (.w4 265925728516378394 246649915370970150 246366636371156078 120406610220094846)) (.seq (.w4 363599976394719866 352426038823435 251997724991230030 260579232918867038) (.seq (.w4 73540206121133018 246790652867845514 193591933745826514 64075224619490702) (.w4 19073311976000958 41597503438915210 263260924733623714 246790652859325834)))))) (.seq (.seq (.seq (.seq (.w4 120408740523873662 5277666556291511 363598928514983026 42715565047586227) (.w4 52991441829167626 336864775727941406 313776027829472334 375700140605375686)) (.seq (.w4 16259661724846310 120401602124518366 256079679141253810 246368500526027930) (.w4 193591869376109354 265931608520727590 186411671675930666 367822667966910234))) (.seq (.seq (.w4 363886631287590174 123645572695435358 106186450332615842 59891392705791018) (.w4 193595752049872290 190495709058374486 266072345904487966 187256148270587270)) (.seq (.w4 322933271779284302 364726416575801438 14008737329028194 121529589453226570) (.seq (.w4 78745276989376734 325143999939677558 54537157855741182 6545124306879751) (.w4 246926163380080542 45250854392111210 124908113825957226 31737048971546054))))) (.seq (.seq (.seq (.w4 307976410150015798 344181939580898634 170929384099748774 21606492331518098) (.w4 75456268145750 329968754773524486 364722620563398030 272408302959266658)) (.seq (.w4 122803519657811522 88034492348180798 305478941245376154 322932189392340706) (.w4 369650640380304486 62041144278720030 103664428133581381 110408574980129390))) (.seq (.seq (.w4 107742138802963498 155592803272304882 62002347829301634 59464971209738250) (.w4 102529324053890698 371484823534636450 118856582158297194 255659502742343110)) (.seq (.w4 272687162476142142 4159880084921734 363606406143608106 78181906275142419) (.seq (.w4 110410863981955250 120545599520581178 327285654128887238 121535980338086478) (.w4 343470856106878910 162349345258669058 134056376929554034 128467628182543546))))))))
def a23 : List (Nat × Nat) := [(2627,36641758318012505630903007681527954424060470498756711892035796902769907032070),(372,2535526530933855183503116562939933),(2599,1257824460501580220477384171693),(2483,7012989925879145156896562881771366593733839983426187873763042492854583326),(2669,12856987990114467199287884064707856976896892868080570407927842),(1900,155185376369813274689787682609250240135176),(2585,345761116327500846066661562766401409892369),(2591,62267096166057830576029742),(321,386140061852176044589536674172208198797133893939331076),(708,7012966329342537603321798185333591827440617107835845761217800432559308817),(912,425323419476982940655479713848004185722601688090666880855756295118784334906606804724812933299046037867435355775097720483492543900331028405927942)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109425714387160641 58901505832586326 105908183459366554 272823407301175314) (.w4 271279783313087586 46513866850901574 375948936339204222 16818484222821902)) (.seq (.w4 81520634954618 318282260344935346 266213074884697730 363605362170200182) (.w4 31324074829579143 158404821524219342 31743787832906114 269453202302248866))) (.seq (.seq (.w4 123640926617938238 255659502742343234 272546424987786814 363887906593767542) (.w4 106197448453630046 274791773637510826 127301591696481770 71392977092549730)) (.seq (.w4 112388434424696138 2745315241295874 72410406570370594 59466401476187222) (.w4 356982449849051378 269453202302241634 118856526549297470 272405210820585682)))) (.seq (.seq (.seq (.w4 265931801704209510 128423639124483466 364721327817690658 300239503408179302) (.w4 33288124880724306 162349345258669058 60173499227770594 123648898062813806)) (.seq (.w4 127300977395837170 118860932850582826 363887906803096674 6549577210636382) (.w4 121388800404431382 71426927542865226 121249780913086338 113507303663110127))) (.seq (.seq (.w4 124906284170677390 272687201130978406 26670528288101486 79874136168530318) (.w4 298162700874747154 347836484486767322 175719732917643622 76774479706917394)) (.seq (.w4 322925953107954878 151647772839058966 343475456136250466 32581516910208122) (.seq (.w4 246089563645347414 294915409006893910 182470970572869050 32627009074699362) (.w4 251991355561018529 52287655881671454 372603013677515606 145312451177153402)))))) (.seq (.seq (.seq (.seq (.w4 255801279441742090 88035927047347774 59322666032893014 58759698938006638) (.w4 246371000287038590 123647948776211046 59885633197647890 134204531827351018)) (.seq (.w4 246084315495865886 363603103144024918 44543915445101727 329823395665216358) (.w4 294925888716341782 106197449522881658 264943937554546770 122804352830345250))) (.seq (.seq (.w4 371484823573044058 157841188611762282 367680315546734806 255798698233111514) (.w4 363887906804276766 121387738461218910 173040450682554790 261851423928816722)) (.seq (.w4 110413539745664274 124063774645620514 123639303260806718 107735816499168794) (.w4 246368775344688502 38351277246943623 122800990044619870 363458315367255783)))) (.seq (.seq (.seq (.w4 118435026718623442 151505961469283746 124907687437248606 61435562366805206) (.w4 157846377011416394 272405678841865798 244250037989875266 71599482018594)) (.seq (.w4 38773485137626262 104922484136151250 362331659565861974 76920783709212066) (.w4 45533664972047614 123645573697830922 67350419518725514 266215441321234642))) (.seq (.seq (.w4 363603103084388926 120545367499903367 117307421803358598 121247401659404678) (.w4 4160077659311558 21748565822866730 251991742063378938 111114933788417418)) (.seq (.w4 122804516074751642 107742293424679338 343477358909526658 367680302830525838) (.seq (.w4 14004888845658206 57776533592674846 56227081284028638 31323147394427370) (.w4 166706842901353394 253827862399356358 364722620563398022 375277743437323098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 41587938599699050 251991746358478218 343477371804126650 363604713697123726) (.w4 173038707177329031 39336508443266974 296787980547984714 53693827878556469)) (.seq (.w4 244541790905238034 246366387284417322 111824329236588363 238627753803061958) (.w4 238064752482785958 120120732874644058 255794171414776050 240738807742405738))) (.seq (.seq (.w4 261849409510514310 234686945385326410 231168400799242746 227649856212638094) (.w4 224272070590011702 263678447066749122 217375714610976902 213153465402202110)) (.seq (.w4 208368249060136834 203864503399552770 200768179867948682 197531110258316838) (.w4 196124525646648798 122943973807955006 12602110539533630 308998211757867278)))) (.seq (.seq (.seq (.w4 183032812339663742 118856620809201258 46519759503432382 271137972081596778) (.w4 235250518101530878 194857012077337706 194012557154260374 10064407639694878)) (.seq (.w4 42292360463712622 493300654735362 111114933623784610 63968184252565758) (.w4 97884720699213662 322933619675965498 244258073738157102 4152436942114122))) (.seq (.seq (.w4 151505961361939234 21754900725172366 123645573697830922 246368775344694854) (.w4 343477371786042762 265932896778526094 119556785298712670 103797649624990786)) (.seq (.w4 270995624049183854 40329406008335934 59464790764355870 375280260395895526) (.seq (.w4 246650611164455898 22316175587613470 67343070941741174 352507627770802) (.w4 266067995099202718 343477358812535654 255653262099684750 71003919479187550)))))) (.seq (.seq (.seq (.seq (.w4 289012676844920086 107463417053644034 111960479584423094 177403257004296334) (.w4 120401602374738374 104923188521013638 59463455075403498 98165061705860366)) (.seq (.w4 122794728090304522 118856582394354682 272407263856627142 4159875731627054) (.w4 151511437667281022 308434329981229914 363884578069351718 49330213213677662))) (.seq (.seq (.w4 86907377005040510 337141934130537318 140670871507118318 301252246705867670) (.w4 272401108897440294 67487373135650370 151507035429212190 145216999896716374)) (.seq (.w4 31314609007427997 117732494749406130 124065183651663326 244538844271411318) (.w4 37506555709031022 57210096117679642 122801049979518986 102537596276254278)))) (.seq (.seq (.seq (.w4 255657965055316178 246790713009052506 308429820193613346 335975933413367174) (.w4 183170427368571514 37516876774965262 104923188547487582 59463386505611718)) (.seq (.w4 105908183474703202 203447054021503074 343477358901137618 322933387881029006) (.w4 272546420708285538 118438342763423870 151550186753172030 48768191970477569))) (.seq (.seq (.w4 183882198089010558 117730690971804142 150240638373268958 321523895443194494) (.w4 272401194838329210 364729286459072070 17803955900587378 79454002354257930)) (.seq (.w4 98166212855007686 107742293423892538 266637692366948490 266495846850960210) (.seq (.w4 184015458107463038 255655216137702426 74106711197722718 272823299837202978) (.w4 75939005629406750 70747786 0 0))))))))
def a24 : List (Nat × Nat) := [(586,5620468396639230847806522171606550198969024576),(904,190085919595634599914493662933401032231572324638507025),(953,3163329727305329253581277264100116920388559220354907873285),(1076,190085919595634599914493635694790494880110884830822417),(564,57450689546029936344926021710382069297700003454077450193055676836718898937873),(539,49239042145247753109387717533811183074386756640785)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59745342357703389 326727062522268394 370495220129401054 124065381244667978) (.w4 265227878016034942 251991733473182086 255655216251870618 166847288240311382)) (.seq (.w4 120545440840057223 123641669867086106 39064628245473571 184016690704885318) (.w4 370495249988128018 364726292856897926 353521153809234 193592552282981534))) (.seq (.seq (.w4 111121659706678106 122804516074751642 255655216137702426 107780827992499162) (.w4 31457493750190977 25368352274451838 87293203631375098 56084664435673346)) (.seq (.w4 12597175599177610 121387018023141646 151655044016449542 247635163572669858) (.w4 247673891352679350 331789799287619853 124907692845370794 246085114380098430)))) (.seq (.seq (.seq (.w4 54959249775725986 17803685275828842 26108073253078094 246227926055452686) (.w4 363600869821582666 65938118355753851 284082917426004862 123927353590089410)) (.seq (.w4 276342493191014642 107463417053652922 177542396932590854 284223010715271630) (.w4 3034534258876706 66361013669134970 62279540598835454 59463386330892742))) (.seq (.seq (.w4 97883586729148922 41598985202633446 123641210207014306 272829476321692978) (.w4 253828377706700310 264945836015422758 264805674251133502 193592552296488306)) (.seq (.w4 363881399844936538 343020538552196194 76631980341691002 30048383789634362) (.seq (.w4 124906168087809402 40470109038518554 57210994075829470 145317072447800458) (.w4 355442862969651210 104923188547486758 102529075122211270 105906370998503294)))))) (.seq (.seq (.seq (.seq (.w4 265230811494426722 246226143853354394 151650212357413714 127304804478161106) (.w4 255659502742343110 272546420692950590 272584426959087742 59894815794727881)) (.seq (.w4 193592801407339962 246369097300509994 182611712366941278 255657926486597186) (.w4 81137705969363046 368666139432651114 122937282147451234 104640154492930398))) (.seq (.seq (.w4 366415404664686610 182047649921179966 322925978924426858 256073279673929934) (.w4 181488509743205074 273953877197397166 41587938597609070 266069781891976522)) (.seq (.w4 265928292693121890 113049607284397090 182048916987644882 284083973975769486) (.w4 299422715264707050 60026336358239406 145033192335671650 344738696298302346)))) (.seq (.seq (.seq (.w4 265927571209524282 246646062601011318 107599348298751086 273671929748853790) (.w4 177260921980526182 352387054506190 266067995099202718 181348377856777062)) (.seq (.w4 17849572808528254 121387889848689929 117307778463638202 325599832196320730) (.w4 352026274759950 252000950511670190 260579232918873258 133916528686730694))) (.seq (.seq (.w4 244398385916485002 97468529912519526 266210867181065246 22310566417863714) (.w4 172897492673007067 280000903213287682 340941919505285650 346008670774952830)) (.seq (.w4 244532805620403474 19075339295595306 71113959735306 41728680351696022) (.seq (.w4 246788720144227322 60834500160983422 256779217871374306 375709477730458782) (.w4 119702793703334550 59190050549999486 110832638325099730 59464580280421278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 259027358118119050 41593337612541662 271842827757620642 263260924733629982) (.w4 133916528686730694 118438333838466442 97468529912519526 266210867181065246)) (.seq (.w4 118466461687551010 301962548438696469 46521859784779334 246790712989129506) (.w4 288978464230280542 110834111476605570 278028705745144058 177226150859449046))) (.seq (.seq (.w4 99290966008866782 37509579398905870 102536767408637586 80861570586970790) (.w4 182187979467590454 22310699503133062 322925953155665246 133916339554161398)) (.seq (.w4 97468237852384646 266210867181065246 255655186300212258 144998473134975078) (.w4 377532124517965922 124063748871488378 181202490565665754 258327433173998426)))) (.seq (.seq (.seq (.w4 246650568148067910 157563742324726630 17849572865940870 72412377760475309) (.w4 122943534527253182 96618688879857018 50465278676273358 334887093497823458)) (.seq (.w4 6687086123746962 121527776854348718 117737468239090742 46518359254306270) (.w4 108441209270377246 246366503291520730 41306455329277050 7108512325109338))) (.seq (.seq (.w4 251991750653575414 246650568148067910 157563742324726630 334931134130494854) (.w4 140528042174392221 312799721604451750 59180317910436770 346004844130927486)) (.seq (.w4 244251330775290062 274094618816617254 57211466239639554 41869422121124042) (.seq (.w4 44966900987790730 251991742063379726 246366503291522058 266069781891976646) (.w4 265928292693121890 328799348004426786 114070141746874426 59181937140894834)))))) (.seq (.seq (.seq (.seq (.w4 316451491813067866 334886243017233462 325599857970450970 322925953214644730) (.w4 256220412479996022 61716698085133010 246366503225859310 273813135314323594)) (.seq (.w4 375277743462882922 251991742063378602 193591946705702330 273985513840516494) (.w4 349102288469035937 273949101032936670 322930119252714666 256220412479999710))) (.seq (.seq (.w4 193591933741763282 166568355997752718 145033068022631083 31317744153727918) (.w4 120552218202547238 110840279300378078 5982526573709246 351845959665290)) (.seq (.w4 41589188623147734 251998768743908474 322925953290152362 253540004762685150) (.w4 256220412471483166 166564700912683730 182195199427810334 193591946687618442)))) (.seq (.seq (.seq (.w4 181348369233288590 10204637455820894 38642377010650014 211280229499938) (.w4 145031723594874882 301813263931745566 104360556434230074 46518359307790510)) (.seq (.w4 182195199427810334 246791348664081802 193591869376109410 157560830160477582) (.w4 363603657279741102 283800854236269991 96334984962703362 122937849044608038))) (.seq (.seq (.w4 59464790818359306 314485878707129282 256220335182128090 166564700912683730) (.w4 96061369768285214 367682226829593950 46522963592941022 4159287359118178)) (.seq (.w4 193591873590203126 363884578119687566 48767194441427038 86907875221115698) (.seq (.w4 175430943619221922 334322331172798466 46522950478004814 266069781891977974) (.w4 265928292693121890 24664875459351470 368662583089890750 24035352145888350))))))))
def a25 : List (Nat × Nat) := [(2632,45309405580714654245432392826508417412611166191623),(1881,344185718522448057198512021521),(1816,2832475066284114926766937068190792399865495569),(516,657757196082022565548464676704705834713540986797410991581916886806600328138596357),(2145,21104030016568666578694086765551304709),(855,23203635706246979544124296150776738275690979508241),(886,410085761397599268090104733163808626251533679128576030),(682,104501643082742383382892869045251780726054942274955123122749292561),(1870,7013023625812629745638704424179589044778670565873220347397206220390891537),(687,105736424423541424388170906652490656558856544949946254069743206417),(146,450216285928460999864556442100258020735872311816973710887521543793715836952203808482114256901),(170,103676831651103880971952636826808436694624704696472578288525803540)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 121388804590605105 86910752848546050 20621750777612706 333347596773823002) (.w4 59464971198860498 313782715241137802 244535472837823942 181202825768278826)) (.seq (.w4 266069781891980122 265928292693121890 271880739431584686 330567262565238769) (.seq (.w4 339251424548162890 6123826950899266 354049278806946 37507681015627790) (.w4 100278589568525082 76634515452661154 256081715030067066 181204599452273362)))) (.seq (.seq (.w4 266069781891980122 120403852848340358 117732464665759950 302241923292408018) (.w4 246790639976514858 244395456903970934 255655181910742398 20726549362714726)) (.seq (.w4 96757978890314114 265928292744764854 244251330531237258 193591946687617826) (.seq (.w4 263255031972699534 181485610583657130 367687793204335350 14540370527325662) (.w4 368663506493316114 89162475375494506 170787345438018938 266069781891977854))))) (.seq (.seq (.seq (.w4 363600277133267326 110981682441128127 79307372187159482 54503013768956106) (.w4 157565820981936130 246790712990702982 124771559729571103 274089490590271498)) (.seq (.w4 256220335227346166 313777290746829899 110974891910039178 254808931682913363) (.seq (.w4 151373023591336066 246366503291520730 124910055228642686 101122116715972315) (.w4 16959312160165914 104921681077142394 273672402064443034 333346338516966574)))) (.seq (.seq (.w4 182047619848014030 124063907878347150 256220334977777782 97465793880853586) (.w4 322926253922128926 246650568148067910 157563742324726630 96061369707732358)) (.seq (.w4 170790480620490078 363606522106944610 330944407885880635 38210487948877578) (.seq (.w4 492592062595270 5992215964876822 123497319983939758 120551595314057754) (.w4 119699473990749258 109426569319098130 273672402221075358 278036505405228698)))))) (.seq (.seq (.seq (.seq (.w4 124069585775174358 170785069068390606 244679586238897190 108441621598116706) (.w4 246366503478823634 133917254483383678 193630695953601574 96059243639283001)) (.seq (.w4 170796162833388158 120447210536113190 1760152812856337 119699465192935450) (.seq (.w4 59463798657195906 59329207455911294 315603892814023802 322928070783737322) (.w4 266209046026457470 181207331119366262 72374329961022074 259036089815338150)))) (.seq (.seq (.w4 151373023596324010 72729750146191070 66921846128185369 38783346444668226) (.w4 74077448765602 40331961611650206 329688087229439410 244257369481091942)) (.seq (.w4 22317369642123334 265928103631459366 260583407530745226 372045080476198110) (.seq (.w4 182190212784655802 50985968352562654 249183318782838194 56481503546253646) (.w4 37085588807426426 346858172291022850 49374770134582010 300026295577290489))))) (.seq (.seq (.seq (.w4 301248815022278049 5700222660968606 40323009522273586 41308186148020602) (.w4 363603421049324574 315744755002148431 922269216743794 365434099077153358)) (.seq (.w4 371762364150521270 331370069270661150 266072337187145862 79170049186005110) (.seq (.w4 343473613765805706 72411518918398334 59746063896741530 133917623853581982) (.w4 40331358946437214 354870236446523398 5700222668706734 265928292516167682)))) (.seq (.seq (.w4 170786361609756042 51263805491973562 351115563105459198 301531299346056257) (.seq (.w4 38492963934511198 365435602310595614 73116769611223066 71292198765004838) (.w4 59463798596111742 315605628220546670 322928070783737322 266072337217425790))) (.seq (.w4 133922829106879886 256081994280537394 123649237434960882 182049153299318058) (.seq (.w4 66925100941682782 38783346501945362 351846033457322 41589188495082362) (.w4 251998635523123690 246649979874911814 124071192260713250 4620452041086)))))))
def a26 : List (Nat × Nat) := [(2348,2942744668613054545350098667107095220987059211056224354334),(559,1963447608401413585937621722604010040477291949292203233800766584672795879278277079662936223303299177522724878),(563,8701752955792069284878291752583330),(788,676521559372926249480275959948729268715596),(855,2832475061797726995132360369967863559044186129),(17,426165779607806331940354462907048836881117148512711460638970628317175073145495556),(887,58129214066575543585818133020386750405553496993030251133527497604517782077457),(350,3855443074972053613541415325797071225152941003411323264003952770630697916608737796100),(2131,525765862413795990524987332679066931945429019244582549610203610963972),(403,699662751974778555780193405669157802328098),(40,142240334222968683899357769144895578101298509870299150135010504942438833111376336495105128326080046964740),(2494,212282542620651596503576080615363521512538004381454426480784277508),(2583,3855443100530711449952084422820834525732143179863656291556421891109536963459796836356),(1075,195895063879792132268827387141150577376538035946864935064051844574411465335553918523812110198255074052468627482250200354061447201832077745070094)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 23 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e44fc49f813ef27dc4fb49f613eb27d44fa48501018202640488088fe91f2c3d847940e7b1b80355c6748c47151e2a105398a6414c2297052288ab0dda1aec32e865a0ca618342b6853e0a7a14f029d84e80976120c22883cc06be0d7818982b505580aa41368238045e073404d008100be00f001d8014 else 0x286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f3) else (if page < 3 then 0x28e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433 else (if page < 4 then 0x296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a1473 else 0x29e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3))) else (if page < 8 then (if page < 6 then 0x2a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f3 else (if page < 7 then 0x2ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a1533 else 0x2b6656c8ad895b02b5e56b8ad695ac2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba1573)) else (if page < 9 then 0x2be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b4 else (if page < 10 then 0x2c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f4 else 0x2ce659c8b3896702cde59b8b36966c2cd659a8b3496682cce5998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a9634)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x2d665ac8b5896b02d5e5ab8b5696ac2d565aa8b5496a82d4e5a98b5296a42d465a88b5096a02d3e5a78b4e969c2d365a68b4c96982d2e5a58b4a96942d265a48b4896902d1e5a38b46968c2d165a28b4496882d0e5a18b4296842d065a08b4096802cfe59f8b3e967c2cf659e8b3c96782cee59d8b3a9674 else (if page < 13 then 0x2de65bc8b7896f02dde5bb8b7696ec2dd65ba8b7496e82dce5b98b7296e42dc65b88b7096e02dbe5b78b6e96dc2db65b68b6c96d82dae5b58b6a96d42da65b48b6896d02d9e5b38b6696cc2d965b28b6496c82d8e5b18b6296c42d865b08b6096c02d7e5af8b5e96bc2d765ae8b5c96b82d6e5ad8b5a96b4 else 0x2e665cc8b9897302e5e5cb8b96972c2e565ca8b9497282e4e5c98b9297242e465c88b9097202e3e5c78b8e971c2e365c68b8c97182e2e5c58b8a97142e265c48b8897102e1e5c38b86970c2e165c28b8497082e0e5c18b8297042e065c08b8097002dfe5bf8b7e96fc2df65be8b7c96f82dee5bd8b7a96f4)) else (if page < 15 then 0x2ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb097602ebe5d78bae975c2eb65d68bac97582eae5d58baa97542ea65d48ba897502e9e5d38ba6974c2e965d28ba497482e8e5d18ba297442e865d08ba097402e7e5cf8b9e973c2e765ce8b9c97382e6e5cd8b9a9734 else (if page < 16 then 0x2f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba9774 else 0x2fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b4))) else (if page < 20 then (if page < 18 then 0x306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f4 else (if page < 19 then 0x30e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835 else 0x316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b1875)) else (if page < 21 then 0x31e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5 else (if page < 22 then 0x326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f5 else 0x32ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935))))) else (if page < 35 then (if page < 29 then (if page < 26 then (if page < 24 then 0x336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb9976 else (if page < 25 then 0x33ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da33b26760ceb99d633aa6750ce999d233a26740ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6 else 0x346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f6)) else (if page < 27 then 0x34ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36 else (if page < 28 then 0x356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a76 else 0x35ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6))) else (if page < 32 then (if page < 30 then 0x366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af6 else (if page < 31 then 0x36ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36 else 0x376a6ed0dd99bb237626ec0dd79bae375a6eb0dd59baa37526ea0dd39ba6374a6e90dd19ba237426e80dcf9b9e373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b76)) else (if page < 33 then 0x37ea6fd0df99bf237e26fc0df79bee37da6fb0df59bea37d26fa0df39be637ca6f90df19be237c26f80def9bde37ba6f70ded9bda37b26f60deb9bd637aa6f50de99bd237a26f40de79bce379a6f30de59bca37926f20de39bc6378a6f10de19bc237826f00ddf9bbe377a6ef0ddd9bba37726ee0ddb9bb6 else (if page < 34 then 0x386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1e383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bfa37f26fe0dfb9bf6 else 0x38ea71d0e399c7238e271c0e379c6e38da71b0e359c6a38d271a0e339c6638ca7190e319c6238c27180e2f9c5e38ba7170e2d9c5a38b27160e2b9c5638aa7150e299c5238a27140e279c4e389a7130e259c4a38927120e239c46388a7110e219c4238827100e1f9c3e387a70f0e1d9c3a387270e0e1b9c36)))) else (if page < 41 then (if page < 38 then (if page < 36 then 0x396a72d0e599cb2396272c0e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca239427280e4f9c9e393a7270e4d9c9a39327260e4b9c96392a7250e499c9239227240e479c8e391a7230e459c8a39127220e439c86390a7210e419c8239027200e3f9c7e38fa71f0e3d9c7a38f271e0e3b9c76 else (if page < 37 then 0x39ea73d0e799cf239e273c0e779cee39da73b0e759cea39d273a0e739ce639ca7390e719ce239c27380e6f9cde39ba7370e6d9cda39b27360e6b9cd639aa7350e699cd239a27340e679cce399a7330e659cca39927320e639cc6398a7310e619cc239827300e5f9cbe397a72f0e5d9cba397272e0e5b9cb6 else 0x3a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d223a427480e8f9d1e3a3a7470e8d9d1a3a327460e8b9d163a2a7450e899d123a227440e879d0e3a1a7430e859d0a3a127420e839d063a0a7410e819d023a027400e7f9cfe39fa73f0e7d9cfa39f273e0e7b9cf6)) else (if page < 39 then 0x3aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b3a947524ea41d473a8c7514ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274e0e9b9d36 else (if page < 40 then 0x3b7076dcedb1db53b6876cced91db13b6076bced71dad3b5876aced51da93b50769ced29da43b467688ed09da03b3e7678ece9d9c3b367668ecc9d983b2e7658eca9d943b267648ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d803afe75f8ebe1d7b3af475e4ebc1d77 else 0x3c0077fceff1dfc3bf677e8efc9df83bee77d8efa9df23be077bcef71ded3bd877acef51de93bd0779cef31de53bc87788ef09de03bbe7778eee9ddc3bb67768eec1dd73bac7754eea1dd33ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd1db9))) else (if page < 44 then (if page < 42 then 0x3c927920f231e453c88790cf211e403c7e78f8f1e9e3c3c7678e8f1c9e373c6c78d4f1a1e333c6478c4f181e2f3c5c78b4f161e2b3c5478a4f141e273c4a7890f119e223c427880f0f9e1e3c3a7870f0d1e193c307858f0a9e143c267848f089e103c1c7834f061e0b3c147824f031e053c08780cf011e01 else (if page < 43 then 0x459087511de267f4eba8ef5412a05351189c610f3278141309d054a1a6b0524290cd495242f507e9eed0c4a190526e863d16c28f44e1ca0c133c1f8d4b1a821d079a6db51e6a1dd491a2d951bca5412d5222452a87a5cf319e603cbe7978f2e9e5b3cb27960f2b9e563caa7948f281e4f3c9a7930f259e4a else 0x47088e210dd1fdd5266a3f537d27064b349081385a1cc4ffa7ef1302a61244f08c5115f9ffd44968ccd172a6b84e8c8cf140f20ef403c8195368a6c951f0a404fe527b84d62a46944e292d5178a471001260c4bfc88a94819fea4ecca2a93a99f1f3ea49015200277a47f0878939ca81240609b652c726fc)) else (if page < 45 then 0x4b6ea31d18822ea4c988bd1148a31c508c7cc52d3292042768e3d473a1684d72a179372a1c24b8aa1150f39f543f347e0d2c7a8b94c109dbcf981f6e4be49a9142722b242089e19042275b516c9b5d03e279a474c873d19825c34c467f0936925c13da6a2892dc20e650ea97e9073a80d3dca99a5354234a else (if page < 46 then 0x51c0a21cf78a05c4e38809d1201eda4440877507e20f84fea88fd39525e14c44a445089a00a51d0a38931aa93650f8a3c101ea90c502a84f904b20cf50a09954f6aa817513e8320f8ca0f04dc2897d04821b34ed4a2f5085281f4eac7ebd3a8a22f43c09b350a41f6c4ac48d253aba5614ace7f18fb59f95 else 0x22fc))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7881 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-7881)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 1, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2945) : wantedMask i=outRhs i := by
  by_cases he0_23 : i<1472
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
    · by_cases he11_17 : i<1088
      · by_cases he11_14 : i<896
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
        · by_cases he14_15 : i<960
          · have h := outPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := outPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := outPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
      · by_cases he17_20 : i<1280
        · by_cases he17_18 : i<1152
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
  · by_cases he23_35 : i<2240
    · by_cases he23_29 : i<1856
      · by_cases he23_26 : i<1664
        · by_cases he23_24 : i<1536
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
      · by_cases he29_32 : i<2048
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
    · by_cases he35_41 : i<2624
      · by_cases he35_38 : i<2432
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
        · by_cases he38_39 : i<2496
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
      · by_cases he41_44 : i<2816
        · by_cases he41_42 : i<2688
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2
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
