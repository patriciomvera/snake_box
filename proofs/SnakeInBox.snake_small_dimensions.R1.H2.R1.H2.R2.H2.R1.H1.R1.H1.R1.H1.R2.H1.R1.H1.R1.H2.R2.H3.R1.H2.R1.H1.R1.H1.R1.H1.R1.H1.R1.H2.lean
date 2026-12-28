import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x468119043c10d043010b04281090420105041010304000eb03a40e803980dc03640d603540d303480d103400cf03380cc032c0c803100b302c80b102bc0ae029c09502500930248091024008d022c089021807101bc06d01b006a01a0064018c05f017805d006c01a00640180058014 else 0x80420007e41f807dc1f607d41f407b81ed07b01eb07a81e307781dc06981a5068c198064018f063818d063018b06201860610183060416f05b816c05ac164053414b0514144050c142050414004fc13e04f413b04e813904e013704d413404c413004bc12e04b412c04a41270490123) else (if page < 3 then 0xab82ac0aa42a80a982a50a8c2a20a7c29d0a542930a2828309e027109c026f09b826c09ac26a09a42680994264098c262097c25e096c2590960255094824d0928248091024008f423c08ec23a08e423808d823508d023008bc21c086c2190860216084420e083420b0820207080c202 else 0xddc3750db836a0da43680d8c3620d8035e0d003340ca43270c943240c583140c4c3060c143040c0c3020c043000bf82fd0bf02fa0be42f70bd02f30bb82ed0ba82e90b7c2dd0b5c2d60b542d40b4c2d10b402cd0b302cb0b282c90b202c70b182c50b102c10af82b80adc2b50ac82af)) else (if page < 6 then (if page < 5 then 0x1114443110843c10c843010bc42b108041f107841d106c419105840d103040b102840910203fa0fe43f80fdc3f60fd43f40fc83f10fb03e70f983de0f703cf0f343cb0f283c90f203c70f183c20f043c00efc3b80ed43b20ec43af0eb03aa0e783990e5038b0e283890e203870e18378 else 0x1454513144850f143850d143050b142850914205071418505141050313b44ea13a04e613684d413084c113004bf12f84bd12f04bb12e04b512c84af12a44a6128c4961250493124848e123048b122048311f847d11f047b11e847811d047311b84631144450113c44e113444b1124446) else (if page < 7 then 0x185c616183860d182860818005fd17e85f917dc5f617d45f417cc5f217c45f017bc5ee17b45eb17a85c317085bf16ec5b516d05b316c85b116bc5a7168857915dc57515cc56d15b056a150454014f853c14e853814dc52a14a05231488521148051f147851d147051b1464518145c516 else 0x1b6c6d91b506d31b306c61aec6b91adc6b51ad06b31ac86b11ab06aa1aa06a31a1c6861a146831a0468019f067219bc66e19b466c19ac668199c66519906631988661197c65e197465c196c65a1964658195c65519506531948651193864d193064918cc63118c062f18b8627189461a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1e487911e4078f1e3478c1e2c7891e1c7861e147841e087811e0077f1df877c1de47761db47601d547541d0c7421d047401cfc7381cc872c1c987251c907231c887211c687191c607171c587141c4c7121c447101c3070a1c207071c046f11bc06ef1bb86ed1ba46e81b986e51b906dc else 0x21d087321c887021bc852212083520d082b20a8828209c82620948232088821207c81d20708141ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ef1fb87ed1fb07eb1f707da1f647d71f587d31f447d01f347ca1f187c41f0c7bb1ee87b91ee079f1e7879b1e5c7961e50793) else (if page < 11 then 0x25b896c25a895d257095b25649582558953253c94e253493e24f493824bc92d24b092b24a891a2464918245c914243c8fd23ec8fa23e48f623c08ed23a88e4238c8df236c8d923608d623548d323488cf23348cb22f08bb22d88ad22b08ab22a48a822608972254894224888f2234875 else 0x28cca3228c4a3028bca2b28a8a282880a1d2870a1a2848a10283ca0e2834a0c2828a09281ca0627a89e4278c9e127809df27789dd27709db27649d8275c9d527509d0273c9c227049c026e09b626d49b026a89a926949a0267c99e267499c266c99a264c991261097d25ec97a25e4971)) else (if page < 14 then (if page < 13 then 0x2c4cb0e2c24b032bf4af12b30ac32aeca8f2a38a8d2a30a8b2a28a892a1ca862a14a842a0ca8029fca7e29f4a7c29e4a7629d0a7329c8a7129c0a6f29b8a6d29b0a6b29a8a6929a0a64298ca622984a602970a4f2928a492918a45290ca422904a4028fca3d28f0a3b28e4a3828d8a35 else 0x3dbcf6e3dacf693da0f613d6cf563d44ef93be0ef73bd0ef23bc4eec3b9cee33b7ceda3734dcc372cdc83718dc536ecdb636c4dab3684d653590d633580d5e3574d573548d4d351cd4234e0d1333d8cf533d0cf133bccee33a4ce43384cde3364ccf32acca32c88b212c80b1d2c6cb1a) else (if page < 15 then 0x43a10e243510d243450cf432d0c843190c543050bd42e90b842d10b042b10aa4281058415d056413d04e4135044410d04240fd03d40f103b40e10374065018405d01440490113fd8ff53fd0ff13fbcfee3fa4fd03f3cfce3f2cfc93f20fc33ef8fa33e88f9f3e74f9c3e58f903e30f70 else (if page < 16 then 0x46a51a7467d19d466d199464518f463518b4611183460918145fd17d45d517445cd17245c116e45a11674595163458916145811584559154454d151453d14944e113744d913544cd12d44a9128449911d446d1194445110443910c441910344050ff43e50f743d90f443b90eb43a90e9 else 0x4a4d28d4a2d2894a1d28349e927849d927249a5268499d2654985258495d25549452464911243490523b48e92384899225488d21f4865215484d20f4815204480d20247f91f647d11f247c11ee47951e347851df475d1d5474d1d147291c9471d1c546f91bd46ed1b946dd1af46b51ab))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x4ce53374cc132e4cb132a4ca13224c8131f4c7931d4c613164c513124c293084c1d3054c112ff4bf52fc4bed2fa4bdd2f64bd12ef4bad2e94b9d2e54b8d2da4b652d84b592d44b492cb4b252c84b192c44b092b94add2b64ad12b24ac12a74a952a44a8d2a24a8529b4a692994a5d296 else 0x5165458515d45651554535149451514144f513544a5125448511d4465111442510143f50f943050bd42e50b542950a1427508541d5071418505d41650413ff4ff93fc4fe53eb4fa93e94fa13e64f953a84e9139c4e4d37d4dc93714da93654d913634d713564d513524d213464d1133b) else (if page < 20 then 0x543150b542950954215065411503540950153f94f653d54f1537d4de53754d753454b652d54b352c14ac52a94a4528d4a252854a0527d49e527149b52694995261497525949552514925245490523d48a521d485521147451cd47151b546c51ad46a51a54635189461517945c516d45a else 0x5a096815a0167d59f167a59d967359bd66e59b1667598565959616565951652593d64758f562b589d619583960d57b95d9575d5cb56d95b156b95a15679593563558a562558455f1568559955a5555553551d54454e153154bd52b54a9528549d525548d521546d518545950f543950d)) else (if page < 23 then (if page < 22 then 0x5f0d7c15e6178a5e217875e1577f5de17755dd17715dc176f5db57695d9d7535d4174c5d257485d197405cd57315cc172c5c957225c657105c3d70d5c317035c097005bf96f95bdd6ea5b916e15b816df5b796db5b696d35b496c85b156c45ad96a75a9569a5a6568b5a296895a21683 else 0x669199e665998b661d985660997765c99716585960657195b656995965619566545950653194b64f9937649d91464398f663bd8ee63b58e3637d8dd63658d362ed8b962918a3628189f6241887620987661c9868616984260b1825608581b60518115fe57f25fc17ed5fb17dc5f1d7c4) else (if page < 24 then 0x6eddbb26e89b9f6e79b9c6e49b8d6e05b7f6dedb776dd5b736db1b646d15b386ca9b1d6c59b156c39b036c05b006bc1aea6b9dae66b59ad56b3dac96af1ab26ab9aad6a95aa26a19a8269fda7a69c5a666995a5c696da546905a396891a216875a19685da1567ed9ef67b59bf66c19a6 else (if page < 25 then 0x74edd3974d1d3374bdd2e74b5d247475d1a7451d127441d057401cfd73e5cf173b9ced73b1ce17375cdc7369cbf72edcae72b5cac7295c9a7261c7a71c1c6f7155c4570ddc3570c5c3070bdc2e7085c1f7071c197061c157035c006fedbf86fddbf66f89bdd6f69bcd6f29bc96f0dbbd else 0x79e1e7779c9e6b7969e4878e9e3878d9e3578d1e3278bde29789de247869e0f781de06780de0177fddfe77eddf777c9def7795de27781dda775ddd47725dc77719dbf76eddb876d5db476bddae7671d9b7669d8975f9d7a75d1d6e7599d657591d617559d55753dd4a7505d3f74f5d3c)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x804e0068015ffb7fe5ff77fd5ff37f99fde7f65fd87ec9fad7ea1fa77e99f977e39f8d7dfdf787dc1f6f7db9f5f7d39f4d7d31f437d01f367ca9f287c8df1c7c59f137c3df0b7c25f077c09f017ba1ee07b79ed37b3dece7b35ec37abdeac7aa9ea37a75e947a4de8e7a25e867a0de80 else 0x87f21f987d21f387ca1f187b21ea87961bc86ee1b886b21a7869619e86621828606177859a15c856a150852a149852213484ba11b844a10384060fb83e20e483860d7832a0c983220c7831a0b882de0ac8232068818e04e813204b811e046810a03e80f603b80e603880ce02c809601c) else (if page < 29 then 0x911643490a641f906e41a905a40b902a4078ffe3fe8fee3f08fbe3e08f7e3d38f363cb8f163c48f023b48e963a08e7238c8e2e3898dda36b8d963618d663528d463238c6e3088bae2da8b322c08afe2ae8ab62a68a8228e8966247891a21f886a211884220f883620c882e20087fe1fe else 0x998265f997a63598d2627972e5c997165c096fa5b396c25a79632586961257b95b2562952253694ce53294c653094be52e94aa529947251693de4f4938a4e0932e4c092f64b8928a49d923e48d922e48a9216481920247f91f247991d246e91b246b91a2460917245b916a455914244b)) else (if page < 32 then (if page < 31 then 0xa45a908a40e8f5a3328bca2d28a2a27a89da256894a22a887a17a83ba0b2820a07e81ba02e80aa00a7f19f9a7df9f627d69f367c59eda7ab9e9e7a69e5678c9e0a7719db67499cf672d9bda6ec9baa6dd9b526cc9b226c49b0e6c29afa6bc9aee6b79a966a49a5a6939a1667f99de673 else 0xacc6b30acbab2dac72b1aac62af7abdaaf4abb6ae8ab9aad3ab42aceab32acbab26ac6ab0ea9aaa66a1ea7be9b8a6de9aaa5f697ca5e2975a5ce957a55a955a552953a54a94fa53694aa522946a516944a50a93fa4e2937a4da935a4d2933a4ca92ea4b692ca48291fa47691aa466917) else (if page < 33 then 0xb24ec8eb15ec55b146c4ab126c41b0fac3db0e6c32b0b6c29b072c1bb066c13b04ac11b03ec0db02ec02b002bfeaff6bf9afe2bf7afdabf3afa6be7af3abb3aebeb9cae3ab8dae32b8aae26b82ae02b7dadeeb79addeb76adceb72ad7eb52ad06b3facfab3dacf2b3bace2b37acd2b33 else (if page < 34 then 0xbbeaef9bbdeef3bbaaee9bb9eee6bb5aed3babaeadba9aea4ba3ae87b98ee60b966e58b926e48b91ee2db8aee1bb856e0cb812df9b7c6df0b7aadd6b742dceb732da7b62ad61b53ed4bb512d38b4d2d33b49ed24b462d17b43ad0cb42ed0ab41acf5b362cc5b2facb3b2c6ca6b28ac94 else 0xbff6fdcbe62f97be5af95be52f93be4af90be3ef8ebe36f8cbe2ef8abe26f88be1ef85be0ef82be06f80bdfef7bbdeaf79bde2f73bdc2f6fbdb6f6cbd9af2bbc92f0fbbf2efb))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2216 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 40, refAt (2176+i.val)<12286 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2216) : refAt i<12286 := by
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
  · by_cases he17_26 : i<1664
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
          · by_cases he24_25 : i<1600
            · have h := inPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := inPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7232, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2216) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 7232, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 176558913640276637 132509402774836134 291406231850099359 297313650109124006) (.w4 113369181793886878 46796204887315142 70159495574003890 56789992542636742)) (.seq (.w4 113084661458608398 299139251732030098 70607271693490 168960420839235926) (.w4 266489807951041742 176138372049608942 165727856747680658 309977713439084214))) (.seq (.seq (.w4 310687499859723526 119979918024024727 165868632932030022 310123209875065946) (.w4 176279079564808806 296609975615163542 110551047467111338 71633648025822)) (.seq (.w4 166004938013352278 105632472335584950 311103707948975682 311567113323614890) (.w4 178107094781859141 128287780578337202 55803623411483786 311526452824575402)))) (.seq (.seq (.seq (.w4 176564677525441610 310123209875065946 176141099302589030 296609975563391890) (.w4 110551047467111338 300263433592177698 132509411355206270 56368325531600794)) (.seq (.w4 168120423972151606 191899238933172914 17951453728153078 176981092009706734) (.w4 132509411354940006 118572543150301847 132509402859376014 39623424016749478))) (.seq (.seq (.w4 311669002789391650 44403225411001846 111680263078355558 132509402859374114) (.w4 16965766426629030 124342316151538058 165582695347721126 31992106630976102)) (.seq (.w4 27092694721043962 217237824659590682 119416968108774794 311524468725058978) (.seq (.w4 165164940956605606 165864183209857626 267199581411675238 173462405558510190) (.w4 113369426480799126 177127180913283782 5281029563552678 41448180329808282)))))) (.seq (.seq (.seq (.seq (.w4 300263433597158606 97040639330161266 168397535434180162 19774735953363326) (.w4 113652683739168786 166009361646821554 311285621171621558 165297866088325781)) (.seq (.w4 43280821535445606 23855611230520626 105208271299874142 121389796984032258) (.w4 180221219380992602 176983514195889434 165864187504955998 41448369308369046))) (.seq (.seq (.w4 168120093153232206 36380647186174578 173322260775901710 17521866724647527) (.w4 45254526524134038 165019736815768466 34973332582765158 166007029407219726)) (.seq (.w4 126988639998512822 40188792936011086 23861771165696138 164879368551334582) (.w4 110554354581181014 4157049742363738 166007029406957574 52254615615246006)))) (.seq (.seq (.seq (.w4 131944915079332462 124349600501137802 84237127178193726 176981413966321694) (.w4 132509402764743254 194428888656481382 270009980445066202 177123508583865090)) (.seq (.w4 165864187504431694 34973332589843058 166007029407219726 126988639998512822) (.w4 204422428300743906 190775650689816014 165160474303468454 110554354581312094))) (.seq (.seq (.w4 353465359731802 36380647186170894 173322260775901710 112804479387735343) (.w4 298859357302884930 40887717180017998 190773318446683194 168678928681867866)) (.seq (.w4 37225694896128150 72973845897217230 308716766763616842 70160599615218278) (.seq (.w4 66081630393408918 299139251732024406 41452346586370738 177127180913282198) (.w4 6829163459839582 173325378801565706 7820390559057738 166145735621541890))))))) (.seq (.seq (.seq (.seq (.seq (.w4 114358196613616238 176982449179665034 190808893838795374 197811996662891405) (.w4 112525327829241138 191897693800172842 119700878408617250 190773181105902534)) (.seq (.w4 165441962165215846 5282816373886094 105624475019837662 234680872081752182) (.w4 311524447065150270 70160599614949194 113650661053892162 113373541001928882))) (.seq (.seq (.w4 73742494405838 266491500269478230 176138372049608942 310123209875723154) (.w4 111258385589670502 23863479498154602 283099455866866822 131804302247136934)) (.seq (.w4 115758287177582126 65656055095039278 70160599423459982 294502323442353730) (.w4 113369207563160754 300269150403231746 168116305281360110 166145671082349458)))) (.seq (.seq (.seq (.w4 168401864586234950 165727856747677278 209743524400402102 50598827292429410) (.w4 128987958986479326 165723793580688950 310679756032249526 6128116441648346)) (.seq (.w4 298859769642290606 165441962064287370 132509402859375706 168120003022623654) (.w4 110833590941879226 120832254204122614 165305674160475766 310123209875067486))) (.seq (.seq (.w4 168679036191445606 110551047578522830 166149768316256478 56790405065934402) (.w4 168260607557312782 132509411365557054 168397535320544166 177971674509648523)) (.seq (.w4 209770882393245558 165727856747684458 72080446136958 25832564140351830) (.seq (.w4 72979549604216842 296609975615168770 105627017724233310 292953408084313666) (.w4 166005277187838638 168116335221608118 26532728675865266 165723793660120670)))))) (.seq (.seq (.seq (.seq (.w4 26532715885465270 311242611327831578 165723793712947298 112803302446796470) (.w4 168120058845923354 132197194025603762 311528123576288774 297314345904444882)) (.seq (.w4 168960412383387050 57359578322899654 299139251732024390 173323351815822922) (.w4 176981435473138606 115761723257197482 85359874658965323 72552380966439362))) (.seq (.seq (.w4 69034424608296038 129241706944726594 112803633279205550 132367316617077398) (.w4 132090845225224034 165441962121957026 165727856747684458 296609975615300222)) (.seq (.w4 110551047467111338 168120093153231070 71428319206642290 168401357766329930) (.seq (.w4 197780069034038194 283093644775719666 129974994061303378 209771285892630358) (.w4 165441962266665218 165727856747684458 187397126305686142 7814304353951982))))) (.seq (.seq (.seq (.w4 105628555499208706 292953408084313666 166005277187838638 168116335221608118) (.w4 216779629962007218 67211657712700550 38495665295134374 165445629952853530)) (.seq (.w4 309977713378267754 310683063157202346 169101162747461634 110551047578522830) (.w4 293370238729521134 173323351815822922 168114973706752942 177404743165219750))) (.seq (.seq (.w4 298862251205037274 53976849142058662 115765296564995602 310683063157202346) (.w4 57359578322899650 299139251732024390 173323351815822922 176981435473138606)) (.seq (.w4 285526318585811882 190594919630837385 267193774626899046 216846686228255334) (.seq (.w4 119841731615331625 176981435472879018 39478259249092427 111822821673733258) (.w4 38495223044576478 177706718 0 0))))))))
def a0 : List (Nat × Nat) := [(2214,402943176431430529933944490725071567372313),(2201,1712053709181903408210131138648802683753439531977568933329874545000476),(2207,7563957798872821063745),(2210,23386847520622848215406314449520411362753904238652),(2211,76773652545058076441428029),(2213,318794431991399165009013594507419246623000899997483072),(2028,4868285913491627197249407802884175),(273,10304097981033518733904489842319498),(1540,3925274196788834857951056814916577254204629024),(1490,3925276919047770225458764521922443907605061664),(1355,10495509370755301056110710251159659457158150799543032378181039962816798075194866659856753274038987921545406773994693361000480)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 216815174107469449 309977713336190846 301816601390816682 296609975615163542) (.w4 71633715005022 53135636881285462 72979549604216842 99580902016879546)) (.seq (.w4 56649019012351558 292953408078940854 166005277187838638 177123530173124278) (.w4 190813562344116914 274934130471800361 295620299075814858 176419829854965366))) (.seq (.seq (.w4 132509402730271666 293511250006741926 297309170642132314 190773627694155014) (.w4 310683063157202346 296609975615296194 53135636829505118 101549259740348426)) (.seq (.w4 77485116345093050 297731889730095306 173323351815822922 176981435473138606) (.w4 285491134213723050 66782430557080778 236791659633642858 250167952964649526)))) (.seq (.seq (.seq (.w4 191901413088365694 45248457752513986 176982779807338090 132509402764743262) (.w4 633922302059114 115478624792151062 233695808646973715 132509402859375954)) (.seq (.w4 38360385612125094 81700162899086262 267199581411677486 113373528164868718) (.w4 110551047578522830 46796479765217502 237077369623085058 234680876376850626))) (.seq (.seq (.w4 56368325542610890 168260607557312822 132509411365557054 168397535320544166) (.w4 38360385590239154 234680876376850626 243235387313427054 165864951967843566)) (.seq (.w4 176982449179660910 291789820758006354 166145662440637510 272828750182288314) (.seq (.w4 177264155992465542 177123530139964014 123189393528263338 165723793496671330) (.w4 283102955149299382 169101149872656046 297317403878950774 299139251732022342)))))) (.seq (.seq (.seq (.seq (.w4 173323351815822922 168396448683463598 177127180913283778 168114303590667174) (.w4 311242349263233679 111822821583554834 38495223044576478 267199194950080222)) (.seq (.w4 168964565482283630 110551047578522830 36521389015112274 56368587527232014) (.w4 272117658257137974 293370238729521134 173323351815822922 168114973706752942))) (.seq (.seq (.w4 177404743165219750 309976347551014834 274934194856043151 165723793583048150) (.w4 270045349490396854 112805041849964021 126038661007089442 39622707696572630)) (.seq (.w4 132085888812522242 190778571370204834 165441962063365986 267199581411676778) (.w4 113373528164868718 296609975615296194 41447428794287710 300263433597158606)))) (.seq (.seq (.seq (.w4 493648729412210 36521389015106578 234680872081753446 293370238729521134) (.w4 173323351815822922 168114973706752942 177404743165219750 273074818546212786)) (.seq (.w4 311106254647525550 196545333579418986 165441962108461358 169105556468212330) (.w4 166149768316256478 168959325744729670 110551047578522830 272828750182288314))) (.seq (.seq (.w4 177264155992465542 168397535320543854 176986872870539878 274934194856043147) (.w4 311104193038452182 45254526584689298 165861632116985450 310683063157202346)) (.seq (.w4 296609975563391810 110551047467111338 300263433597158606 42580325254632106) (.seq (.w4 353465105186830 36380647227589646 173322260775901710 115060044706193330) (.w4 243269853239778950 110271797225915490 53133695650173546 212590177746954))))))) (.seq (.seq (.seq (.seq (.seq (.w4 173323283042075658 176982449051731206 73925732062665298 252837717575666642) (.w4 273107923120755898 200624921148720982 176279092369364266 267199581411676778)) (.seq (.w4 113369460957586030 296609975614902978 41448369392125534 34978336344834050) (.w4 62707680067782682 272828707233008202 177123538763194502 237077408154981034))) (.seq (.seq (.w4 130115108787915686 493880598403870 173323283042075666 310683406589170278) (.w4 224970891733931195 129976767807168082 177125583132101634 310123209875065946)) (.seq (.w4 173468435703075430 168120093153230998 36662130788602482 234680872081752182) (.w4 186728752051065454 49049834443965577 112807133511879758 126597058247593086)))) (.seq (.seq (.seq (.w4 291687337524661158 114212253621622094 243270209857195210 129831713942475962) (.w4 165441962165212046 309977713428730466 310683063157202346 168679040354421910)) (.seq (.w4 110551047578522830 43278042556334302 166149768316257586 105626446455970386) (.w4 92684765087468610 292953408083002958 166005277187838638 168116335221608118))) (.seq (.seq (.w4 110305508582822578 105489363955163717 176982449179659354 234680876376850626) (.w4 216846574559105646 108444851352572905 111257028410938278 243269853442253383)) (.seq (.w4 176981431146317074 53135636881019494 212590177746954 132509411419030538) (.seq (.w4 167274894306677566 45675476328451642 109427432593362590 176560588830744058) (.w4 165723806508979110 353465291838058 132509411419030542 208646948469445438)))))) (.seq (.seq (.seq (.seq (.w4 45672959361095274 115200036045136082 87337032611339770 67204180124567978) (.w4 102113760219302974 353576789674186 234688087660634382 176560588925901394)) (.seq (.w4 309977713439478678 310123209743209134 187395425502696038 57355927591133422) (.w4 43278042544409670 168120093153232178 285525223367185010 166708633910846081))) (.seq (.seq (.w4 111260412858669502 296609975563391806 41450564070871978 39059719212171266) (.w4 176982449219640746 234540327867319318 168114398300933298 67206194556113730)) (.seq (.w4 121641861108795234 121249054972904518 132509402775360170 303926339580038362) (.w4 165723793495235322 110306474845998774 110271522291910937 67204180251714178)))) (.seq (.seq (.seq (.w4 267199581411675238 169101248521511534 176982797099406542 105625712054175326) (.w4 497716117833282 294637421751239866 173464085002259614 120797436013384306)) (.seq (.w4 105204715040480126 297311919262600066 165301310519576070 165723793580954222) (.w4 65663527070830262 103660588432164714 310822705345662578 105624788533838870))) (.seq (.seq (.w4 234541251340207886 294642949262214722 7812195737472158 73828497691334) (.w4 173468006321165518 166005272888021822 309977713377219186 310123209639793326)) (.seq (.w4 310683406589170278 131525807977435847 128850326744801226 183316804312439862) (.seq (.w4 72974176664486954 56365366265977398 295478595173158066 6264018901475510) (.w4 166284810713372758 165864166029464234 111256358345708146 6306156652729006))))))))
def a1 : List (Nat × Nat) := [(285,3077578836217377807250141275584660545643312824441442525248),(749,32155533967466840811659579021062438188911587196944),(1355,2256102852292584285335719468493869015112932179283901276192),(580,9371657632409121972303),(1540,17678059590372567110850808615062281376523841182759112963383312),(2193,10160583964894395868899902482209595555906519571179572974872192959541534736),(783,10709572832180247077883362068922397),(1201,72543113134676623303434319),(44,97096018711190712575341374498581493319831033510807857807703121925)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 121113188215750833 129691625005713270 132509402899227262 131484190860579754) (.w4 168114462501569606 132509402775491494 195132710429951071 165725859628122134)) (.seq (.w4 113368090736530026 175711984986792567 239324337555964746 74300890619878) (.w4 204005275244235954 73396402193375054 106189658389939778 113369203267535966))) (.seq (.seq (.w4 165019835557421682 111680258782990938 57355665536781382 281127134040628650) (.w4 66502206374481266 310681963419602238 176981435472880234 310436875348808618)) (.seq (.w4 111677437025394957 113930379297719391 97461962841593390 56368823721197790) (.w4 249182146256896002 71145998187699778 165441953517341162 38354373788111470)))) (.seq (.seq (.seq (.w4 91558680530848058 242283518282892878 165300181124449818 165868594236031154) (.w4 309977713336847730 165723553062395702 176986872912088758 177263997078799966)) (.seq (.w4 191899354693735086 27379332150919658 34138317944722250 774071223910642) (.w4 287323667981212386 249181441948060822 164875756527487686 168255041129615982))) (.seq (.seq (.w4 122661300361692766 128847706803210082 131106443004549862 310123209592214106) (.w4 111255035504562794 165723553062396522 176986872912088758 92680792445588847)) (.seq (.w4 193023185692333734 310398207978049102 67210729999630514 168116090364432014) (.seq (.w4 111680258782860202 57355665721855066 132509402899357098 249567912992379814) (.w4 121108351913762854 200767226355580930 295486961831577442 129692677259075934)))))) (.seq (.seq (.seq (.seq (.w4 299845228346017346 310257599167668462 90431968880565874 310123209875722950) (.w4 176279105242993550 165864187504432042 168261127098273462 270401364590269106)) (.seq (.w4 129698363815166754 165864187515704230 258046107530268342 270436247187561570) (.w4 165723437142315690 132509415650038378 35261477728198151 176981328064089574))) (.seq (.seq (.w4 120232802432782950 194992651508320074 132509402775356142 44409911664151642) (.w4 45529653577844014 255659128854482538 71358772741426 165723793616347478)) (.seq (.w4 111257028411331182 638419187440739 66780945662938430 124204765628932734) (.seq (.w4 176985644624580198 110553340969161642 54961950488235098 165723793711629858) (.w4 207243400402144950 39617643801811670 132509415650038698 298858704582515415))))) (.seq (.seq (.seq (.w4 304633159338757742 114350830642726246 36387875612590086 238340098437219342) (.w4 120826765384947374 241724970695460694 5277894197445938 300272732190605314)) (.seq (.w4 128567666352263998 125330515219910250 165301585454502570 166145671071732318) (.w4 168397539554168502 176984463492946647 165723445721240490 493034483028586))) (.seq (.seq (.w4 132509411419030546 125192569458170503 86770612272696766 176279105253739658) (.w4 111116290922582934 305471519607136867 170791008865686950 268606952056234594)) (.seq (.w4 167269238755362622 297731580449850958 237080624970801462 32723087615263722) (.seq (.w4 36521393260922170 292952243956286482 177123530181644970 132509411354940006) (.w4 58340828008352858 111683450014729778 76493129241790582 65657429483261038))))))) (.seq (.seq (.seq (.seq (.seq (.w4 214524222556669782 121108248740831202 177123530284142158 268636724764414566) (.w4 126031410838443985 167266507170975322 168119126946947414 166145671071732646)) (.seq (.w4 270434460584709814 75507979708468326 65663502382467198 120233197735053142) (.w4 223146715976762638 42715191411539986 300264507513831426 165723793616343874))) (.seq (.seq (.w4 132509415650038378 288307291655605418 124204765628924706 294637421688594406) (.w4 168112933692837022 165864187515704230 241718339308424886 75930200796503558)) (.seq (.w4 310118472308688994 51581282943607402 217551657944416482 32729972225678289) (.w4 66783578232133982 128848913855876466 165723797919567306 132509415650038378)))) (.seq (.seq (.seq (.w4 265650686378216538 40889740282631750 165864187515569254 114071151081886318) (.w4 66780683511439975 228496767827119494 132509402775363054 27629188638248026)) (.seq (.w4 84379075885859394 129271066105417110 132509402775364198 75934422715665510) (.w4 122345518485802094 165723793576369554 26253491393892022 46659590760504814))) (.seq (.seq (.w4 167266524279800286 46804670352005894 32441127120733338 300264507295466262) (.w4 168112633045129170 166145671071732646 241720117424885430 75930200796503558)) (.seq (.w4 310118472308688994 352347555996266 234681164173351342 166007974267132498) (.seq (.w4 32272177056256830 121248990522311350 265645756690794326 128985910251422618) (.w4 131104982921317878 168119182845222354 166145662492414886 111256358345707190)))))) (.seq (.seq (.seq (.seq (.w4 75507996921635434 270471732278265966 125752882430414241 241755864488416166) (.w4 176984076970823001 261111423413457510 216673560509874922 267193516968713710)) (.seq (.w4 173323617954370150 24426417733803503 269586436619570482 70607145081558) (.w4 176982522106683734 132509415650038374 26255402667314266 119278717226779318))) (.seq (.seq (.w4 131105738694397518 67626418358655702 176985644635332290 132509407059841962) (.w4 111966131755748422 76211667149588606 277328715392983662 32441127373963398)) (.seq (.w4 166004916402978966 176981435472874814 290139404529144746 270851016637483962) (.seq (.w4 93387185461469006 24418841423711894 66642840833822110 168119083898832762) (.w4 111256358345708114 129693033745031786 287317916914223222 75931665430808674))))) (.seq (.seq (.seq (.w4 176981435472880238 170790866223076266 113789551511015058 89588488831567046) (.w4 131519601805166158 294502280670545474 270857544838349994 492600643100494)) (.seq (.w4 32863210969300994 275916818849792922 165582695347851946 165867898307416754) (.w4 131100928267324874 176981435472876458 105632562637608335 281975806457089690))) (.seq (.seq (.w4 165020110477791914 105596550320427622 294502323510642242 9781262104071346) (.w4 190918840523234998 32441256137923206 101268871356416222 121108352077074070)) (.seq (.w4 119278893356353366 24559436916919954 166145671073961358 168395800091757670) (.seq (.w4 309976098470823518 124205895162863590 270435938001815662 177122129928195686) (.w4 310117390029099622 47217557536215974 31818698 0))))))))
def a2 : List (Nat × Nat) := [(279,11155909658622854436176954391625866),(2203,923334692245217415),(2207,435590343633536544758636195313748411809820),(1697,6198714044199899611184),(1188,179608048625326843684950040213913247698022270675288096),(1545,38688024570136484206845957),(1887,3529334885208819244587300386234373),(1717,1471349135435004483094830882448307997869332740407332044816),(1921,8707786542980711719047),(1830,702368063395142001948942020842984321712160),(2061,71334187301535801412272190),(242,2679063)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201049250961102513 176414602891043450 165864178914628174 176981435472874814) (.w4 188383971152073642 165723432836077726 294496078732104939 188382426228657330)) (.seq (.w4 34128843077387202 131521199466283702 29063165398420894 287319373056248970) (.w4 177123530173124198 111257028411069030 75930179321930346 290173769685076086))) (.seq (.seq (.w4 234542492636750005 168112040128879118 173322260776030830 24424088556114754) (.w4 298540439931130454 188417443148401278 114350912483562129 65659787380329754)) (.seq (.w4 119419364606150502 165864187504694182 168120093153234010 224304415932617330) (.w4 83536815507705253 167270261141867698 122797219074213426 67626379753627050)))) (.seq (.seq (.seq (.w4 176978433345259370 111680258783253082 76494241856293978 5285908881803362) (.w4 168119784195162114 224304415932617330 114350912483562129 65659787380329814)) (.seq (.w4 262549501937256294 28640970292533478 164879368634827578 111680258783253082) (.w4 111966131755748422 310117372796143742 300263433714998790 132509411355202218))) (.seq (.seq (.w4 290131622882377846 55803490248857831 111256358486216022 66647354792806510) (.w4 176981435472880234 55803490248856211 221732954544606490 66084404934022550)) (.seq (.w4 164879368591705930 309977713397666406 267160043074291838 118154681372447846) (.seq (.w4 221737232252607678 121809685774539058 15558388189040034 42433656262033426) (.w4 164879368750438922 166145671071732306 309977713378266806 173320534114764926)))))) (.seq (.seq (.seq (.seq (.w4 229335488065672002 104360573782267098 112801919509013138 192880953500831146) (.w4 66782002068133010 194435606915648798 164879368644005254 165864187504824922)) (.seq (.w4 75930209571114074 110411782994987126 205270765973210690 234680876376850626) (.w4 114358196613616446 13300193222138134 46796505516015734 5278096082142362))) (.seq (.seq (.w4 166145735621541890 165024169327268462 110451996871429814 46655897032532573) (.w4 256495775514960306 221732954544606490 45956079353795990 176981435472879018)) (.seq (.w4 224974503733927035 262549394498847722 65656055053753466 294496662672443238) (.w4 176984287283315994 309977713377219174 75930179288894574 173326469794177646)))) (.seq (.seq (.seq (.w4 32440431304971074 43278042573112354 168120093153232178 4155799772795506) (.w4 42291621708497274 260265697193697334 225820127162210446 266353017696621222)) (.seq (.w4 176982779887813902 165723441426272846 111256358345707190 173461258752172650) (.w4 277332104112734246 174022181567272654 151790030635995386 149538157805375686))) (.seq (.seq (.w4 148412382451143474 147005059106017586 145879210737602914 144612629175931282) (.w4 143346030434128322 141938698499199462 140109136918811142 271698727184175650)) (.seq (.w4 138002081795609146 137012963711324734 135887463235392070 134902107542458954) (.seq (.w4 59605060300769774 304629126128538158 114354189577560374 266353017640260258) (.w4 165441949280830734 168256385490424426 173322960857797090 177404897769755566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 16396215897490330 251712388839571462 1341084335673070 165300245384205202) (.w4 165159490715324102 194433876135842702 168120093153231258 165726546688414322)) (.seq (.w4 196368841621835446 24424583541359990 67347748044743322 165723793708615554) (.w4 32440152288726106 42291621705614542 300263433567016342 132509411355202218))) (.seq (.seq (.w4 55804112994734511 9083836533375366 1344949829698662 165162286825802838) (.w4 111256392755778146 309976098470823518 76211667149588606 173326469794177646)) (.seq (.w4 43277767672660118 166145735621541890 9781382265639534 212169252209018) (.w4 226061372278637746 225255910124230798 165160474176062602 166004929288409694)))) (.seq (.seq (.seq (.w4 41448326344414018 21885651351997610 34129586293382522 189366012232797478) (.w4 176419842626749418 5282945169166950 14432496756392858 165582695347721026)) (.seq (.w4 290978477710479030 267192185436441894 125755850045457006 164879368583978898) (.w4 165864187504955990 76494241856293990 173327680941000802 70808983245634))) (.seq (.seq (.w4 166004937880576342 211512110812854 237038896370353330 46655729528672890) (.w4 229054154821305322 293094141253976914 114357535149071010 130255094814149522)) (.seq (.w4 115758261407518322 1338215381014758 168255075550303150 41452483972764338) (.seq (.w4 168120093153232178 212169391542898 45537032331527346 165723793576496746) (.w4 237784929982451382 56790366215676174 78463557160994374 112520358644877450)))))) (.seq (.seq (.seq (.seq (.w4 127585299994973778 273103112751486638 58339513707075862 14426883194290294) (.w4 173327380222378134 177263997173833782 177123513001513882 165723441426272846)) (.seq (.w4 111257028411331182 57355665589871210 75930179288894574 197638872165189750) (.w4 35256130306120482 123923316430147186 176984124226080234 244429876767167402))) (.seq (.seq (.w4 197702689754514733 119419506251209037 258045885076014922 176983424011142690) (.w4 132509407059841626 290166944723438682 122794203793923249 165723793582525762)) (.seq (.w4 304064908087889590 143064001404670626 144893554395779058 146160144547647382) (.w4 147286010095803946 148552617427275602 173040906042543926 150100665376378646)))) (.seq (.seq (.seq (.w4 151508010196081650 133634851766996706 230322219172435326 165864509712303646) (.w4 176982449070871154 234680884967047730 45954833814328126 29070754849528959)) (.seq (.w4 256638463000249014 252979073565656698 67626418358655702 165442318753275306) (.w4 168255062603403878 32440620292051774 51441010178851914 166145735621541890))) (.seq (.seq (.w4 290166919046828654 118293524740252177 267197962168371066 262549587904497182) (.w4 153478889085149238 156856691887771938 160234503280595330 162627117894799834)) (.seq (.w4 163757029302931994 110554354591925530 133494423451799850 133072339732467402) (.seq (.w4 176138006944353982 169380984035806914 177127425618547390 113650574943129458) (.w4 168401533822633630 76212843992128290 310117389976012910 72172405244890202))))))))
def a3 : List (Nat × Nat) := [(300,284787270017103),(242,84627205634418803057278981),(1338,77077655000001495723925639),(1345,386143897089722903467784064829099909836505438543405061),(155,3163290818661390806832877803591361167322660345481953394729),(1593,275402448211755022194842017574935483495832563608715269),(1921,1062962223612305543),(1736,5111761489373937494485471894962208),(1404,7464520979518884872796121711779888),(512,2665983569337499723378946914575441367991743102586687681778900277780485)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 270430079681634481 161783152537178434 42291621858448194 168120093153232178) (.w4 72167191020507762 66642815222222217 21885991800604546 72136640880646430)) (.seq (.w4 5278096051339642 300264722043830278 176982522106680130 165723445721240142) (.w4 132509415650038378 98594068907887718 75930200944348342 111262448576563298))) (.seq (.seq (.w4 188380870221079146 228490759083200078 119275766817691134 165441957870769062) (.w4 132509415649907302 267163449096211614 66782002069184542 175156753083473654)) (.seq (.w4 238903568126382918 131105738694397590 294496662797223938 270430577922083570) (.w4 76493129241790582 176982530824014958 165864187515966378 309977713397666418)))) (.seq (.seq (.seq (.w4 39626865314144879 122513686600680250 67626379754540666 111258041971967850) (.w4 165864535407925270 79877906169171638 112945762437500038 33009944176296838)) (.seq (.w4 303507821905903634 127722721850106386 216947914295284326 132509407070458790) (.w4 243547836389302803 1338215384947362 65657777334190906 111254060720000366))) (.seq (.seq (.w4 216948227825800002 119135029085934506 132509402765008186 9647112013190054) (.w4 229473465012912130 66642892374737722 275922801741596538 166145671071601238)) (.seq (.w4 113087977311898714 263253107681198578 165723793614245318 216109574366138038) (.seq (.w4 120967610019415046 291117549866909698 227926065397698170 124068129832501942) (.w4 173321612235838054 165864535407925270 83537080866410166 128713763992177034)))))) (.seq (.seq (.seq (.seq (.w4 122520000417173038 130817550630194542 55102723279621762 111261151477171754) (.w4 111821339916702526 165722376365736434 310119099457147814 186941525785256554)) (.seq (.w4 171912566541978558 299139677110080274 56371933323791022 68618212218703026) (.w4 128713764140813958 29062332431666734 120967610255089022 177263996984690534))) (.seq (.seq (.w4 173321612235576242 216948227825800002 132509407070458790 310123089398006258) (.w4 16081576357208682 277328557327718674 122514000211416458 181063892096195986)) (.seq (.w4 43700435609257262 13581680905618622 165441957859365786 111821228149117554) (.w4 216947914205365518 176982449052390314 122478134025720426 41026981612820694)))) (.seq (.seq (.seq (.w4 255516338291412334 43699009494385834 227926679647749098 165722376365739102) (.w4 216956298068823142 165864535407927918 166704806111317686 10204750191460614)) (.seq (.w4 260406494639623338 98307710571056070 120967863649896010 218077821565608130) (.w4 177405013689047126 41028450443137638 216948047621721178 165864535407927918))) (.seq (.seq (.w4 119105790112239286 263396959110760298 34974324722178354 219205800005533710) (.w4 70529812726938 53417034436647690 633733177607358 165441957859367246)) (.seq (.w4 309977713428992622 263252884481708862 122513192647852858 176986855769313894) (.seq (.w4 166602045706802090 119134750102722865 164877354252179138 165723441426272850) (.w4 1337893154262106 42720985294504322 352052181537602 36239905403896846))))))) (.seq (.seq (.seq (.seq (.seq (.w4 216952127706569230 132509407070458790 79596251876198511 226948530893294710) (.w4 263398183304105518 9922274320125294 36522484182614018 165301211791563278)) (.seq (.w4 111821223854150254 122513192647852858 114349722549949030 216952131886717450) (.w4 166145666787382182 58904356567617206 295059835914094170 114349722643143478))) (.seq (.seq (.w4 177405013622987274 111256358345708146 263251806444921450 165722131308675898) (.w4 310121676445256854 132509407070458790 127721429152204427 59186863516223058)) (.seq (.w4 291965638453036062 120968958683449194 5848403481133318 58898658213561514) (.w4 165441957860936854 76500284690205766 1337893153873210 216951895737828454)))) (.seq (.seq (.seq (.w4 165864535407927918 196402799853932214 636752599908518 113365290318110534) (.w4 76494327755639898 130677715130715230 55243456443123246 132509402765007966)) (.seq (.w4 58941857149952622 189506268717189933 84375296209128370 284785999331263450) (.w4 256360496903295626 8375003699683050 177263996931474406 173327676678673006))) (.seq (.seq (.w4 122513192717847742 130818495625893910 310119099457016426 106048911217759142) (.w4 128706161903864714 190496881630055790 16821598272816082 234540383807800602)) (.seq (.w4 634622261396738 130818495515788262 55663362541162114 1344803760309774) (.seq (.w4 177405013697299258 111256392756171366 310121676444607082 132509407070458790) (.w4 255552128288754878 83530871271001009 284791312205809226 177262334801679654)))))) (.seq (.seq (.seq (.seq (.w4 45954279650169778 166145898590444042 165863122363815958 44302525504623206) (.w4 186548415085219345 56655465603599918 292954086567514846 165582703949321134)) (.seq (.w4 120967270779259994 114358669192136522 263254529414466282 166007029406826498) (.w4 176986855769314110 190527418727207850 206957717273249749 169662210024874562))) (.seq (.seq (.w4 234680867786659110 130818495502419178 55663362541162114 176560554401138190) (.w4 110552705314263986 76494327628368986 255510913824005434 114350585980068458)) (.seq (.w4 216952131886717450 165864535407927918 211565007104316018 56649908071761526) (.w4 169668025329190866 224972867429799206 70508336192678 234687228666904598)))) (.seq (.seq (.seq (.w4 177404992264934286 173321612235838042 111120280864099434 66079886533791086) (.w4 114354266901388382 216952131886717450 165864535407927918 190524751521452658)) (.seq (.w4 83537098962179729 128707669446430342 242422052538098102 284791312266626190) (.w4 190491658711401530 165441957871031214 263254761324483182 119136287607688362))) (.seq (.seq (.w4 165727852441831254 173460258138950834 177123530305378326 45110408884327018) (.w4 303644461995562279 38075411250744962 216951887187608662 165862765822809002)) (.seq (.w4 303681716543492710 224972867409743489 70508336192678 234687228666904598) (.seq (.w4 173323282977464758 165862765881530390 303681716543492710 258050055427135785) (.w4 114492946933548098 51722403790394662 111258054908383834 48207894))))))))
def a4 : List (Nat × Nat) := [(2203,112711552868487),(2180,2274859783998200952230794823528033113222676509),(1870,8855216357839773114415),(1619,88064559658410023003822076792037171214),(1557,2341916610058506038138527241740184528955172918122720509983),(1183,3509248094312695321954035744383023),(1815,428378336538444516659460317231),(320,10790670287478747449671385887547439),(367,120321871700929722866771059944556703700668685082045733768478861688142188224517)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 111120280957814205 255510913823999830 132509402765009514 105730617765995118) (.w4 224412709179427778 96901224720567018 130960225204768330 26251529491776658)) (.seq (.w4 115758248523531006 233419990161103478 42010318549490438 166001445916180606) (.w4 216952127655580274 111115728372700074 66079886533791086 310120117498616926))) (.seq (.seq (.w4 51761612387455590 98308466438774597 130678750228056770 233419989967897342) (.w4 166004924843229350 173327676678673010 177123530305378326 76494327590359658)) (.seq (.w4 196121556606618718 195844811528276222 165442318590347970 166004929288409698) (.w4 195874798992035510 238339097640240133 37085082231313870 56365366520226235)))) (.seq (.seq (.seq (.w4 211886265259334822 216952132001272410 132509407070458790 130816386849216391) (.w4 176980705275743882 166145671071863398 28641055012785846 130819393134461590)) (.seq (.w4 211885530818092898 114358480097315854 48063482255448586 633965120914622) (.w4 113369362054317226 66079942418171326 165726190155007818 173327676678673010))) (.seq (.seq (.w4 176986855769314114 113086615759688618 255547494192973950 174022997469764893) (.w4 29067353118676454 10069325558224359 34973272299209738 203823375835923422)) (.seq (.w4 240598065713446914 165864187504559214 292206484163334766 216109648460583590) (.seq (.w4 34699055817097498 111821223905268650 166000174606517050 49610266376113846) (.w4 237079456898811062 197243862669788442 120967610037501990 67626418358652218)))))) (.seq (.seq (.seq (.seq (.w4 110554367466344058 176984012460461146 197282818168263594 85922674112668193) (.w4 130960220913607154 127720935034127906 265650047457103434 216952127655578710)) (.seq (.w4 124060613632922538 263252974698175582 176982453514609258 22133593318560358) (.w4 13019882191526514 41030962997166894 238346180182483390 48772959302917866))) (.seq (.seq (.w4 22730223247361362 4292667359298134 176419572200964110 165582703937917518) (.w4 216952132008350318 24418471879447466 165723793614245318 55667596204412598)) (.seq (.w4 119139332780655238 176981435472876138 5277782724346503 492583356930286) (.w4 234680880705242122 119135029090780246 165158064776611670 173321612235838050)))) (.seq (.seq (.seq (.w4 124060613693741078 263252974698175582 176982453514609258 303749307517571686) (.w4 40750075535525422 32863245243455154 224546677707309218 66079886495392186)) (.seq (.w4 165160474303466906 113087861249348194 165722178567869926 177123530218607442) (.w4 224511610492490346 262129840757088698 351850172579958 36663230294458382))) (.seq (.seq (.w4 29070329604938254 85925556119994490 166004920697950798 216952127655580274) (.w4 255512696138568618 309982351945831910 165723793614250606 114358337248005814)) (.seq (.w4 219346696539539010 168114389598805618 216952131950941074 165864535407927918) (.seq (.w4 27626426974146230 236791810073891822 21041107090736466 55246316800246318) (.w4 83393655712187950 1345113162452554 119138022684558138 120965617207805770))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255512696138566026 263252974585714150 165582703937916010 111256392756040294) (.w4 310121676444476010 132509407070458790 97892115700092046 266910925410600518)) (.seq (.w4 66783574186724910 165441957871027802 173327676678673006 70863629801822230) (.w4 165723454402530798 76535473418473142 498480359348505 234688109135593474))) (.seq (.seq (.w4 165160474384472886 166004929288409698 39622896680637042 13723037040811103) (.w4 5278096087782862 128705178503675906 120965909274627386 165582695301061726)) (.seq (.w4 216956298068824686 310118841849811882 132509402775360106 243547836535446623) (.w4 226242670134232326 633733175903422 255512893743241550 166145658186306126)))) (.seq (.seq (.seq (.w4 263254765804522586 177124749824166998 176982453514603974 187364580083307110) (.w4 90990477830719066 234681482173023874 166004924872860198 173327676678671430)) (.seq (.w4 216948047439270722 165864535407927918 225251596739645110 32441127123354506) (.w4 130535723416748034 113092031662592622 165726426391578722 310121676319952042))) (.seq (.seq (.w4 132509407070458790 31883915245683975 114071185472819814 243582672873522074) (.w4 119140969071578477 181208864276549194 55243460848848518 43284210160961070)) (.seq (.w4 111258363998699930 39625636825211498 45250605217028118 176982453514603974) (.seq (.w4 267298010270732902 170227178451437918 252695936585112894 306322936853499438) (.w4 130818517169408746 55663362541162114 309979697656956430 263253301002311702)))))) (.seq (.seq (.seq (.seq (.w4 176981435472876138 62561097183339118 260862348747671114 177267862445165190) (.w4 114073139631821482 127719388977339355 119138211721052346 99010861272340750)) (.seq (.w4 235953153185746286 294776393859144666 114351148551179042 278456282787415618) (.w4 9641623945683494 175008447673073666 176279113832930398 309977713428992622))) (.seq (.seq (.w4 125469775280280382 177124749824171322 176982453514603974 301221208162767462) (.w4 237045789787359966 184302495110597810 284221116576894318 111258042034096894)) (.seq (.w4 216948047403360874 165864535407927918 45285347132247734 120965119139193361) (.seq (.w4 72127567955098 130536792863610062 111256358396298502 216948047439274602) (.w4 130957111350989738 74662962067866434 74522220303287938 75506528058416526))))) (.seq (.seq (.seq (.w4 165723454402530798 112951298530414262 306319134545910878 45248805512220286) (.w4 28359499524148874 263253301096160350 176981435472876138 238344774702047854)) (.seq (.w4 37514888134074090 633320884864006 218924286502568158 165723522989497602) (.w4 173464243804901998 177123530218603622 250837737087373930 114351148551179042))) (.seq (.seq (.w4 307590278611797570 166145735375652014 176986855769314114 191371843657339818) (.w4 246507872091447829 101263060346276682 126738006052503946 277752182993262622)) (.seq (.w4 70529818887374 273525346691519806 130678750395305546 55240419838594698) (.seq (.w4 176558711803151918 165441957870113682 309977713428992610 130534456633921006) (.w4 176982449046356478 31358739614995050 109148126352575429 109181094734012610))))))))
def a5 : List (Nat × Nat) := [(63,1739665033117139509570174878589208861501145093),(1401,505128200642838469887683731503),(2158,2454411750822403378746981395668997),(1870,779202459188338735),(1730,702364074940376035704884081538432147652613),(1782,45311725090969437994586315882167775438923354349599),(2019,10994403053267900507260269003866252),(1815,3509272853113480889938598422773791),(222,3509272853113481034063132347473951),(775,189339092593514613079457039332222601477506494448107592)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 194009627838319645 66783930583551290 185425332537590510 177405013609617490) (.w4 111680263077958230 130542054291213382 7815988043252222 41448442409583690)) (.seq (.w4 176986855769310310 111257028411069354 114075531854291562 74669383096898711) (.w4 301252229567027342 165160856444536682 75515122271720030 165867163879933918))) (.seq (.seq (.w4 310120456635748966 294218198652193823 98314483695422398 258044463501477446) (.w4 128707763960750670 176279113782858902 309977713428206514 114075768165173346)) (.seq (.w4 165722178568785534 310119099457147814 7811091902956410 217235835924550807) (.w4 66783574095108238 185428875986668910 165155603659687118 111258054907990622)))) (.seq (.seq (.seq (.w4 216948047578210922 124060531941118890 165723793614250606 185464622822526646) (.w4 108300140936498145 231869008654306046 28360156704087086 109148671880531502)) (.seq (.w4 125470866194502230 234680811988917562 119140904746291822 165723454446045034) (.w4 94794659229404854 177262356518995526 176982522234085098 260895600274639958))) (.seq (.seq (.w4 219199061194512665 14849134352734238 211121265246434 260857100028149918) (.w4 66783574095105666 234686919601622382 36241047899538906 31319749778538870)) (.seq (.w4 255509457730735742 165441957859364294 166145671071732322 173464243938856026) (.seq (.w4 310121676319956282 132509407070458790 194712821488327775 294360628162009414) (.w4 206957051517667862 105627477235537102 72974176631458330 234681482170015938)))))) (.seq (.seq (.seq (.seq (.w4 36249289941393130 5277825464598538 176560588809638798 111256358396302258) (.w4 75510956211249770 114072791881158126 310121676319951958 132509407070458790)) (.seq (.w4 267790001975663710 282678901321567873 63830169910839830 58760046809385766) (.w4 294783673811797578 176560588809638798 125469775221691314 216948047439273274))) (.seq (.seq (.w4 57217586633315242 119142455274049070 309977713428334442 176982453514605142) (.w4 219874798159467110 304911211056136870 18930916681257930 171776420287547342)) (.seq (.w4 278458103902569490 28366259840814238 119142455169715786 168116305045292906) (.w4 111680610981188506 113092031662591046 165867163879934050 310120456635748966)))) (.seq (.seq (.seq (.w4 284614558313548894 128713763986803694 8100280606859854 36522484182614018) (.w4 173327676678672986 127727304535640162 177124749899930942 165723793614250606)) (.seq (.w4 273949503795990198 56507804651161674 296331777747264054 127725951763421710) (.w4 114357380576648510 166005281486475946 125472760409689178 216948047487376698))) (.seq (.seq (.w4 165864535407927918 194682929592340150 56789850835456954 295339846322554434) (.w4 84377362072934246 120967863466794426 42573105486174974 255516145199942814)) (.seq (.w4 176279092366607462 309977713428992622 177124749948818238 165867163879934050) (.seq (.w4 310120456635748966 42152490762935391 114354911076224646 93945501419116546) (.w4 86069098129458758 38078181749493322 165301594044697758 216952131950547570))))))) (.seq (.seq (.seq (.seq (.seq (.w4 263253301002310570 309976321817513130 310119099457016426 28085973425820582) (.w4 254523891762398338 128705178309559018 172057895440420294 294220023791424274)) (.seq (.w4 74522224566011934 177263997086009418 164879381578847130 125469775272809046) (.w4 66079886740102458 352090902301874 4152891930248206 258046177105477638))) (.seq (.seq (.w4 93949435368898562 177124749948686958 122513987328217690 165723454446046298) (.w4 189684351141088950 204422440960335917 176415186862014598 165723441426272846)) (.seq (.w4 165296981321780918 266177543497519710 54545201007528334 176984012453252746) (.w4 216282379096232874 99012806692115421 113928055688992770 216953725464939706)))) (.seq (.seq (.seq (.w4 165723454274212778 127690154190245558 112944473867354774 184439861056574994) (.w4 26255309236669894 224974662642241098 37232940496388142 8093593188368534)) (.seq (.w4 18930259523732794 351845868568638 36522484216168462 234688525819773970) (.w4 120967507018717778 255512648939276118 165301216076043154 110552705314394734))) (.seq (.seq (.w4 173464243938856026 75509113673816086 165723454402530798 255553558606450358) (.w4 247351648559763081 235812145085874854 18930332589164098 130816086270745166)) (.seq (.w4 240872213468086294 7811181867244254 26247728633941630 128713806893488210) (.seq (.w4 111680267372794454 173464243753782342 125469775283689494 119142270438939962) (.w4 120965905022519170 165868589813663610 176986855690670694 130820681773254271)))))) (.seq (.seq (.seq (.seq (.w4 113652872957468926 165723806509765290 177124750075956314 212305728975344234) (.w4 186873664289049058 236794266651664925 172052208745515026 293367296624759570)) (.seq (.w4 234683251527189526 73116065279711826 74663520400246346 58479864598961570) (.w4 120967610254167598 67626418358652218 111680263089098362 177124749948691050))) (.seq (.seq (.w4 165867163879934050 310120456635748966 79729876718356355 85641311013635650) (.w4 127723263139317830 120971909513028174 70615709715486 114350323866468362)) (.seq (.w4 166004912174995982 216952127840652378 125469775224050602 132509402765008186) (.w4 67627844514550694 130924380468350038 245098328170242562 111258054917954238)))) (.seq (.seq (.seq (.w4 174311413181260394 216954635845701246 176982448993801130 109151386303402602) (.w4 85647684577692703 66785661379480714 70864656246703706 110554363171115606)) (.seq (.w4 75510952043547738 113369104439381486 216948902269490010 165864535407927918) (.w4 212587971655732918 100138715229129946 298157611331032182 56368304085475638))) (.seq (.seq (.w4 59181902759921234 57215508020790918 18648707401059694 244109175806296286) (.w4 109145849993566958 110552705314263722 125469775407418458 174027223773945146)) (.seq (.w4 216954635845701246 176982448993801130 110593945559044714 216246172448393269) (.seq (.w4 128705547645289958 189646632487295502 174025888036490650 67632160830063594) (.w4 176563212994938978 245207954 0 0))))))))
def a6 : List (Nat × Nat) := [(1808,141529463051190790221790884322326828515106829147294048609626202137),(288,129966425483585956948992135),(1536,7748509403795092991822779868782651),(1327,11075537627120062697222776385953821),(1870,277703645616596313930487648783642286161985)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173323282977856825 177123530305378326 200031190258487914 74529710694009634) (.w4 168120338058512438 111258398515336090 220609992449136662 309976369062152310)) (.seq (.w4 85360699203850858 165727856744011422 112809043866390198 225397124299426978) (.w4 353117186234722 171779100606006286 165301589741212430 177124749941609054))) (.seq (.seq (.w4 105764409453515370 260475307577907090 272826856084677053 177123530173123762) (.w4 71852690882268854 191475618580859914 305332753457942150 58619940694722122)) (.seq (.w4 96480726008926946 299146484632716866 177404983682863786 67205842284382326) (.w4 85360699327712346 200062323312105118 220609992449136662 132509402765008186)))) (.seq (.seq (.seq (.w4 303892613561783206 166005277299246138 130641363654872758 112522085108220958) (.w4 130819363145324366 8092566854637358 36239913988981922 88173825567818766)) (.seq (.w4 170086398143301190 168113534924426878 111258033432891990 220609992449136662) (.w4 120964058135334202 203719543880484726 165723793748467002 200097567935373934))) (.seq (.seq (.w4 3871928156887553 48630808787096526 351850172581350 237073413712446738) (.w4 173323347353870058 177124749824168770 165864531102469770 53129992224214710)) (.seq (.w4 237080466015192338 238340098605515790 235670115002025602 166145671039353678) (.seq (.w4 119139577601395802 220609992321075070 120964058237442070 203719543880484726) (.w4 165723793748467002 170120482915689070 10351367252804633 1345417860422454)))))) (.seq (.seq (.seq (.seq (.w4 166005058169409006 120969160597246578 66502202053822326 220609992572868254) (.w4 310121676437396794 132509407070458790 126736533059310307 276761441424179978)) (.seq (.w4 167977010734238746 3874178823949410 164874249121762382 220609992321076590) (.w4 203721442220903638 36239905513078822 9923060243956094 45951904492355814))) (.seq (.seq (.w4 36662130788604426 177124749942002498 132509402765004270 103233641883341734) (.w4 108728456537245894 201044633944264322 130398331849080970 176982453336742014)) (.seq (.w4 132509402800261482 130676448207208587 103097823248974826 58196684506860334) (.w4 247911291302513598 171775351000471098 96203202521535158 108441406825367106)))) (.seq (.seq (.seq (.w4 185281129027407010 29910613962850554 5284813482824358 71668010647782) (.w4 36522484182745098 165441962157343762 173462349673599602 119136334852327542)) (.seq (.w4 66502202053822334 216953570782421610 170085182502409130 165862959235274398) (.w4 310120456635748966 307585060222309031 130815497674754954 234687585338589406))) (.seq (.seq (.w4 166004924995673834 176984012460462910 256392563277501354 293372472219737001) (.w4 56368853836964010 74663511976117830 494743973201082 84802160051163814)) (.seq (.w4 111680267384066990 177124749948816474 120966197171654266 309976347588757366) (.seq (.w4 165864320614598970 310123089517024166 249145666001637990 294220672424153874) (.w4 96340512569101490 74803699542722122 84520985757550662 111680610981316574))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120966197131155478 309976347588757366 165864320614598970 310123089517024166) (.w4 234227556660482662 253962389129725438 207376807414534818 16677695214781798)) (.seq (.w4 492591946858878 234680880705504266 46092453228780342 130961423499460646) (.w4 122515619340030630 67204180124568942 263256204519607930 310121676444472130))) (.seq (.seq (.w4 177123530305244250 166004929288409678 117419710523052658 265080715136800334) (.w4 117167410267495850 176981435473007206 200909582997167471 52150358500117778)) (.seq (.w4 166003464578473326 220614167029289586 105624887591767182 117169098262775362) (.w4 176981435473007206 207065148376552106 207133407212538454 117448760555806185)))) (.seq (.seq (.seq (.w4 84800656888109410 56508637851226782 299145835927373378 116465410816679578) (.w4 41730286856113410 351948980158746 168112048713433102 309979379875517014)) (.seq (.w4 114349533662088278 113089304503583846 35013851273171558 294642094688636161) (.w4 173319284427525278 309979384171008682 113089304503583022 114354610333487718))) (.seq (.seq (.w4 76913872875455459 219445030623542 232568796247163730 38359536186627430) (.w4 84797530235145878 165301220371008642 267190446015976050 922483918575742)) (.seq (.w4 309979375535857638 82973878390950842 71429405956048462 168401357766329930) (.seq (.w4 177123530049132566 177403093856227946 131381007510705919 131105536806947866) (.w4 128846074936498642 10629071401195262 287319033689087402 165726082966031622)))))) (.seq (.seq (.seq (.seq (.w4 168401533822634938 177123530049132566 114354339750548074 131384645284959999) (.w4 115758222793973514 240176785370054658 131520580908162710 195134247837439742)) (.seq (.w4 168392432840286518 216955606584728570 177123259540112354 309979384171008594) (.w4 220614167002287190 176981435472874638 248755149415154659 232294064496909414))) (.seq (.seq (.w4 176981405290791774 111117304534078378 52987962866860334 166145671138312198) (.w4 89304032202559158 96337789592478042 84797530293208646 109006323764889914)) (.seq (.w4 6122890528988043 126881685718765134 17103605712887610 7819381151829102) (.seq (.w4 113653839051161686 165301220371141290 110974900548866654 113089304503583022) (.w4 117304724615927830 176982796946575974 275501833852920426 10629071401190218))))) (.seq (.seq (.seq (.w4 224125375999548887 268742166253735578 272680612471053314 922363828576510) (.w4 216955606584726190 166145666787381930 10629067056030314 165721843750084010)) (.seq (.w4 248086075062554294 234546439649166521 248055112640043602 220614167147119586) (.w4 176981435472874638 242984714646619107 173323287339276810 3454743961637698))) (.seq (.seq (.w4 242992260865002754 165301220382280862 173318541334090342 243022501773249714) (.w4 218813910054149517 225675910605771997 113089304419704298 99575185486320230)) (.seq (.w4 235666571626978795 9221902631113582 269445368247028078 116604017927982350) (.seq (.w4 113789701776280850 6128959317808274 56509325151374586 301820672984417858) (.w4 117169093846048950 248085254608459998 0 0))))))))
def a7 : List (Nat × Nat) := [(536,71029372960151964116844573),(416,539805935177923167702380445725),(1821,460104133357563907622449413579564122365981),(2202,11611021447),(1883,10304006354729826099207606555893776),(1191,4259896992368459228078193998980239831505035280),(1909,36224383792305827228943536320751476741),(248,7121226933903865143325),(335,3911146636223069790213),(1726,43526310563925748804214813),(1554,15865069200934379561095),(1914,407108408720367799998404000577193422750457361874346016),(1762,10825512786999796778278012163867392642928804496952553060029518332182679994638879194132112115032906916247926371947912036941829)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 351948956834697 234680880705503246 39619044040055546 177123259595035458) (.w4 165441962154595250 309979388466106986 267190446015974486 132509402715854974)) (.seq (.w4 243019525387129766 53976698960940689 197813147715308762 70392373773810) (.w4 175577578216161574 165301280528729502 98586797433885278 113648908657168022))) (.seq (.seq (.w4 176984012455484410 132509402765005738 249742205886169263 173607283459558606) (.w4 105623672114846154 299140999772046914 166005281477958650 309977897967751794)) (.seq (.w4 39761787373687474 85361300562972310 113089304503585874 165860197404839502) (.w4 165723793686074282 173606852676259510 35684248532621458 166145671070942726)))) (.seq (.seq (.seq (.w4 165718717024765034 100280625350220427 74522224566018374 98871433691859018) (.w4 114351376322334350 131381454082474158 84516875524315966 176279092306708858)) (.seq (.w4 110974960779861418 117309758365172706 177122172961233658 177789212655162278) (.w4 131102642029662922 245805318522340854 73115292115604046 56368424320042566))) (.seq (.seq (.w4 212723319375942 56655907992312406 75368337547921486 84518249958015970) (.w4 165865750875542186 232288438013465198 220614167002287770 242986853607214222)) (.seq (.w4 165727852368696234 281408616461078198 208368652694000786 30192123413859234) (.seq (.w4 165300193936606030 267190446015976030 71007120304576638 7813209136498994) (.w4 297170675102187522 111821902425032266 176560558620870750 216951973089708386)))))) (.seq (.seq (.seq (.seq (.w4 165864535407926010 232326452767952050 232290250432252621 56649817899600362) (.w4 195557018619545158 168114419592792034 75368337529967514 242989894494258146)) (.seq (.w4 132509407070458790 83958133661469026 30225654174655082 245379811801763481) (.w4 30192200829830682 56508380258569806 251999133807615542 216951977306823114))) (.seq (.seq (.w4 34976678278011642 177123259536965934 267193512673743450 132509402715854974) (.w4 113652996173697958 294639221157068830 168114621477620962 165864187515704230)) (.seq (.w4 53698469674716854 243023528381055822 54959344547077177 242986870772796682) (.w4 358679270984954 212220779365858 42300873271345154 168116219129569622)))) (.seq (.seq (.seq (.w4 166004912108016562 267199581412070002 176981435472877694 254280925378841706) (.w4 114498105227024793 293232452019887078 18093329386640718 264938345454706294)) (.seq (.w4 99012823853243178 165864178914628174 83812582526882414 225675528334804942) (.w4 168255079750502474 294636777393555042 220614167002285026 56367303319555214))) (.seq (.seq (.w4 96477277148487990 117310110507278482 176982796946575974 219629145480864362) (.w4 72268861620950386 235949403789000706 187956129054524810 166145671164137114)) (.seq (.w4 99574463886462054 111818234663472314 267190445945194082 113654981617719422) (.seq (.w4 56367470835736758 128850301084574006 132509402680072266 131069872545534886) (.w4 53693029114776318 294641690852662634 220614167157346986 176981435472874638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 75367203704608842 227368822577138794 117169252635967518 225676061075380246) (.w4 309979379886524490 165721843750084010 75368337530621622 35395510761725291)) (.seq (.w4 168399025618359102 96343789681577118 177405009453061038 29805207025422950) (.w4 176980967451332233 235985627465978470 116886081156750073 3027473263430930))) (.seq (.seq (.w4 42300873052848134 39624803759104342 165160856556081834 166145671071732314) (.w4 227503976565804726 66929005870651258 72270914431683658 72974494600077946)) (.seq (.w4 175147965358082798 248753512937621058 241301701868331318 113646735440938378) (.w4 128849184393070178 219627471505264278 264944998460754298 176419572155877470)))) (.seq (.seq (.seq (.w4 83812582526620586 74663099450721250 29767703310043710 165721843750084010) (.w4 100460842143911606 3316807822016669 124201355314666118 165721972547588694)) (.seq (.w4 92294009075338934 253259925717065529 202030556529499566 83818634085077606) (.w4 216949683769119406 132509407070458790 275497633229802654 272401340943762250))) (.seq (.seq (.w4 63544704783288894 56368308354352798 168392433013039250 216955606584728570) (.w4 165020119067857578 10626747773686378 165721843750084010 92298067819302582)) (.seq (.w4 305196826519473645 267193512673743786 132509402715854974 191899122935370662) (.seq (.w4 111958349404376298 184158587945293186 116888692481917362 56509067315060286) (.w4 1340599041065806 166149862913934618 166008859134990862 42291621708501822)))))) (.seq (.seq (.seq (.seq (.w4 168120058845923354 293370238729521134 92261818239619762 267190445945195302) (.w4 165864187456067710 177405005281955510 84797530238782155 29914445177885342)) (.seq (.w4 62003073512840622 82967715165312622 34834145478641422 113645528341874254) (.w4 303359697230700814 57500255594022066 117167513297949362 92258712906047114))) (.seq (.seq (.w4 168111997217868582 166004929287754674 220614167281078898 176981435472874638) (.w4 15270796042928430 85364172684362570 97182789864987706 110834330484278006)) (.seq (.w4 36523313303322634 116889645996246418 276060051647567970 303362214084026678) (.seq (.w4 168394159585692250 117730446076220078 10910735311899874 168113994403217726) (.w4 166004929299289002 220614167281078898 176981435472874638 77763064120967470))))) (.seq (.seq (.seq (.w4 115481901745246986 196370774279521890 111260116372619970 271841045200181430) (.w4 63545082772260870 56365525255915546 98595739545968738 57500255594422614)) (.seq (.w4 165864260474311346 309977726313894510 165721843750084010 233732345898929846) (.w4 114634680811980853 113652460436136114 29773454403896902 11189710792753182))) (.seq (.seq (.w4 267195183425721242 132509402715854974 111821228206920614 305196375399768547) (.w4 132509402775357534 29804227628311146 223422491593873817 117454679039476702)) (.seq (.w4 98588940885884934 168394159398519986 177121704873102574 10635140190770098) (.seq (.w4 220614167029287718 176981435472874638 11197023981765454 113089304503589362) (.w4 29771379831935590 35008791710827343 0 0))))))))
def a8 : List (Nat × Nat) := [(1698,345747988578281322238567304582553913139205),(75,869289844898258973),(1726,7748194943147907172091897040855045),(1676,76774316465703595977334815),(1560,5152356031836347404184947545202719),(655,579414275476600509119198396447),(690,6369137166117424046308079440224282),(713,9298212961576901730335),(1581,5664950107808741706551266578039842524621938716),(2168,4746561745308848108051818571096081),(211,70729281669877314865455135),(248,579403091805793271697044111377)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165723793492348129 38495715670986422 200627360694601214 36241086553856526) (.w4 5559132937715722 24840310581035162 131239750259377182 124209129403914422)) (.seq (.w4 69034961682892806 56367664109258510 11192098788936254 168394159398521586) (.w4 29772599588494330 100419722040378338 165441957870768810 309977726313763434))) (.seq (.seq (.w4 165721843750084010 100451706748473014 98874508798790157 295480618185460314) (.w4 56507821778602526 210193605948803098 176560309584332894 111680602390467494)) (.seq (.w4 165721843750085226 57496398704610998 225118341267426022 279719690242818890) (.w4 172616700734277202 131103574111226366 3034697389771926 113648247257497602)))) (.seq (.seq (.seq (.w4 166145649596371538 83812664265215078 113089304503583038 287315610486113890) (.w4 100421599064954710 132509402765005738 289708121929717719 216384792542519694)) (.seq (.w4 204002393293524558 56649074677057550 164879098146660606 309977726313108054) (.w4 220614167002810702 98166152778681486 216953253100978202 165864535336620966))) (.seq (.seq (.w4 131068339200660070 29633648963688702 73256931633073742 93663644193064522) (.w4 165019835635012290 114352600269394546 113089304503583038 287318578270638766)) (.seq (.w4 100421599064954710 132509402765005738 231724293918332887 75787221454749798) (.seq (.w4 287315610594643054 165160848003372886 309979379875779162 267190463186013362) (.w4 132509402715854974 1062941055882150 11188658403083246 165721843750084010)))))) (.seq (.seq (.seq (.seq (.w4 100419687767281334 117729767511457819 90571392222825618 220614167029288202) (.w4 275356385848921230 71633715533654 34837594436608342 90989520007790598)) (.seq (.w4 165862705864181314 132509402611387654 168113994588296102 29632690053944234) (.w4 302944260977164326 111678652420003402 220614167029288114 210199842015743118))) (.seq (.seq (.w4 297591139329707094 918373684022530 309979719147393638 200802616883874598) (.w4 117728444484879061 252695064705177306 273667450148818170 10910692461055218)) (.seq (.w4 62558601887419482 56648778297442314 293094222655980726 210200520785469694) (.w4 237077433821498086 117308272265993802 177263997000024090 166145666775978922)))) (.seq (.seq (.seq (.w4 220614167095878250 176981435472874638 953042612065038 35395510544046837) (.w4 918489601741634 267190446006144178 177123530121877630 10670324531794534)) (.seq (.w4 98870252661704761 120967571467735726 176279105250857642 165864187515966378) (.w4 125153877212729014 172194531127396674 72975121660449582 297592273414194754))) (.seq (.seq (.w4 168116064527387366 177123508706546586 132509407059841970 100245532207156326) (.w4 219482387560334914 98875981936004746 125471454566483938 17808882270409502)) (.seq (.w4 3308952541796802 359997974315290 113365127216696430 234546435533767862) (.seq (.w4 176982779749800530 165864187515704210 173318541283103346 262836719393510210) (.w4 293339522267807774 56368304056768250 176135245226247750 126706250197570458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69737558109259686 109848657062465154 32445679839153194 237918457084054158) (.w4 297735334356914910 100281776367280634 176135107800664738 177123517296743082)) (.seq (.w4 267195410904714326 165722389032799686 169979745427329958 73122318631897105) (.w4 172057895329269318 169942237602059026 258749658578487354 199082568473447574))) (.seq (.seq (.w4 176560309644237022 165301220382675858 258608963886717686 130539425769917526) (.w4 241018010592285286 130785562848862826 130964387191658878 183032550397647410)) (.seq (.w4 284785531112589386 234540744598429882 42160264639356650 172051671856251910) (.w4 166145671082480298 75653810958046018 111678588127481326 176982449052390314)))) (.seq (.seq (.seq (.w4 132513805176476266 10209058029867803 211125764817646 52989294412498162) (.w4 169949856880072838 125469779639864098 28366053628386486 174166101477498158)) (.seq (.w4 235674315312534350 130540095921786506 223991867001608898 1062933538865238) (.w4 177121520125678170 173464016181727846 132509415650038590 53137741548133147))) (.seq (.seq (.w4 36523106952874794 294921722857326546 56368149462196534 258749658476911386) (.w4 307730672389919574 70461294581274 111536622157503214 258608963886715674)) (.seq (.w4 177263997086011006 177405009453061018 165864187504693846 241016339789189742) (.seq (.w4 132504377743581802 44544756328274678 269029134516422138 166145666776105794) (.w4 36662130790044482 269060182770129422 234123376969715373 291684279534554802)))))) (.seq (.seq (.seq (.seq (.w4 269023559545593562 110974917779067814 113650815559344270 300263433595191882) (.w4 52991708232094322 100277687433101318 171353031279576642 57494268409618050)) (.seq (.w4 246192455112007862 100142374563941058 170792344596715014 111121706813693570) (.w4 93240340686242094 95774671945670838 168120058845924130 168401357766329930))) (.seq (.seq (.w4 132509402859377586 54821273103471526 23863901572111586 26107085600787534) (.w4 70865261750851082 290837814468611610 165301211731401454 93240340686250602)) (.seq (.w4 300263433572778070 63544794914951794 299139251724027850 176982449179660978) (.w4 36521388971989178 113650811253758478 211404889333942 165018091781817522)))) (.seq (.seq (.seq (.w4 74385497658330806 176564054971058234 301816601255941010 3031257077715882) (.w4 166004938003644418 272117658257133238 88736728173846710 177404743273482942)) (.seq (.w4 162908644413048899 162068192326652474 160656861777171006 159531361301107270) (.w4 167834310476239434 242566273282675354 222719345304215170 155590067379442070))) (.seq (.seq (.w4 152353002064908590 149960387450835162 148412227854602394 145878875730677862) (.w4 143345523628642338 140249212982988762 137856594197155702 135745467322011458)) (.seq (.w4 157982102258257662 173887701871300334 17806751906075478 38632846552796270) (.seq (.w4 133497996935895858 113648367262826502 154605046821490378 57500255786828978) (.w4 176560429895979698 172091829954875994 0 0))))))))
def a9 : List (Nat × Nat) := [(248,70727916480199373986455580),(1493,71031955936720631891206279),(804,262471701000112863929014935557),(75,106114483019807),(713,4766802064043768694015605378236444),(1725,71030775083838350070898705),(1705,1941180094069678215),(1911,5798326905814126132815415939055720492429813461498317677311474981767308563131943469061),(528,326709956321307408741203554201314731081759),(1222,68426537390257680254065439996420799615299617648870626313300970173516587403972888972184509918828625925)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165722981865689881 132649135200474022 165018761857274454 177264155980534442) (.w4 133635659161211382 262836719393510290 110978920657649694 35398946735559451)) (.seq (.w4 168117147063623862 173322260775637926 305612931397881695 198376209426482626) (.w4 28366577622388054 241016357021357062 293231807830631018 278172939446719090))) (.seq (.seq (.w4 100276751091041762 111961811193628226 165301220445454842 174166101445775198) (.w4 1063006586215850 493060262924902 294637400276534290 132509411426636458)) (.seq (.w4 268985004673405758 112945547412966478 176981061935764998 293229948019348394) (.w4 44693144172696386 166004938003644418 212723296833206 299139251727041714)))) (.seq (.seq (.seq (.w4 96759731274322602 167870053198930066 68618555990548693 140671421150990194) (.w4 143204747482566582 144330724701048842 145738052341141506 146863913594458082)) (.seq (.w4 148130495156129710 149260397973671802 149819263436001126 150804395768352578) (.w4 150945098898280226 194573694536453890 110698107218104154 299985403149096630))) (.seq (.seq (.w4 165582703937655722 309979719178326194 134341609899101270 133354149787668190) (.w4 165159490715324102 132509381259498382 92114775685665454 77485116345092770)) (.seq (.w4 88736728294557262 177404743273482942 133389085201599054 26951841071961049) (.w4 220190580255034846 236794893754240486 141798141511408898 165439187543589310))))) (.seq (.seq (.seq (.seq (.w4 309981673338114658 177127339812789550 4160919219274314 56368424318468374) (.w4 174166101540151606 244954678915568462 231447071110140518 278168936372175226)) (.seq (.w4 165301220445454842 176555503412776798 234680884967047730 242847666769955998) (.w4 154464085864026342 157841888666915134 160938212198388130 166145744081850866))) (.seq (.seq (.w4 177404897769758882 154605540631056706 158861483847389870 26951841071961049) (.w4 165582703948926430 215227622070358630 125894500203563222 123361899775596658)) (.seq (.w4 165723437142319178 20618134674541670 166145735621541890 129241075429347950) (.w4 277471330672515182 273953671059410526 128989797285825262 261286373685004254)))) (.seq (.seq (.seq (.w4 176419829854969138 177123268304638786 70607280083630 166004937880576342) (.w4 176981435472879018 252843107773619507 120263188195251718 158825659615481206)) (.seq (.w4 57077205524087346 35400793505334294 102108464464858262 88736899888122058) (.w4 44685769673345826 278175117058054670 212826457048654 297739105285898242))) (.seq (.seq (.w4 300264722322366610 176982522102096054 165723437131305906 111115655267816046) (.w4 309981673395655486 138420570518396206 278203154377415414 56367934715796305)) (.seq (.w4 306176680386956934 75648562755864638 234542853592910210 231169216744984138) (.seq (.w4 120967855069142274 242846760417697506 176560309704662318 165723797918913446) (.w4 111679240876397162 173318541283107434 277006594742358850 176977423829500218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 1091039928193638 78323219111551185 271836904797964470 139967729414377330) (.w4 177264241843575078 165583069020623770 115902383388693170 176981435472874742)) (.seq (.w4 45951256163291043 138845819533069418 136589918022733654 134763831070232350) (.w4 173464333968936674 135601070406438630 42291621697099446 176982453380123906))) (.seq (.seq (.w4 176418485518668606 148553699760180983 150101021857091742 62843886449660002) (.w4 145456311082487862 171352309572636866 136589905143729950 142923104998330350)) (.seq (.w4 141234285207293770 139971719439650666 1337270490828706 142501029969859426) (.w4 145034386373021670 147427000986832942 173182034372530290 271698306277380258)))) (.seq (.seq (.seq (.w4 137997726698770622 137012602934071522 136027492054143242 204566700422009146) (.w4 157702413777834346 158966551753329914 102109869170562994 60871070467295434)) (.seq (.w4 56367097305040654 299146617775656094 164879351514210486 173322960841019998) (.w4 20623176821445550 166009030827902026 42291621705613430 161641916820558270))) (.seq (.seq (.w4 293935314795827682 111258398512714230 93520389685051662 251713118955183530) (.w4 133212106629385970 117023541650589282 165864187459862830 132789881308779430)) (.seq (.w4 132931933056995002 134198325608649298 25512766378147870 116886077091808662) (.seq (.w4 273667488600885598 164877521862854626 57491554060274790 272828565666990822) (.w4 63551757209768878 177123259710768706 267192975658388702 117023541650587970)))))) (.seq (.seq (.seq (.seq (.w4 165718424859771182 25830730323268202 234540319277121978 166145898675637426) (.w4 198517190564744886 39904367354519678 234540327867325010 273630080586552130)) (.seq (.w4 39902644985334082 287741353346662438 297598363449231118 134196685061819110) (.w4 267193658601704034 9500126218882274 117028626948882730 20623181129122094))) (.seq (.seq (.w4 1059107002580994 176986851426767462 132509411355202218 57493809016111403) (.w4 237081243605208290 114357535174232038 117028626948887210 9786394525761838)) (.seq (.w4 1059106762326022 309978361968792166 292812072252052390 83389807324110254) (.w4 59611317989213794 168401533822633742 286619267456736287 20480738491570778)))) (.seq (.seq (.seq (.w4 116748972891902938 253260651741512446 79165960334410290 113647254909032974) (.w4 9508772255309966 165582703949319410 10629251797685054 47781006516622002)) (.seq (.w4 1059107002580994 176986851426767462 132509411355202218 241579490437205122) (.w4 217797725105360150 300263433560855362 166145735496371458 263675247180714606))) (.seq (.seq (.w4 217831848646742630 110838114363310341 263678610172352558 173321607939820770) (.w4 211606608609558 1337893154260146 293227959569550494 82970043097879154)) (.seq (.w4 168397535432869454 132509407059840258 104645311780590502 292244991713676386) (.seq (.w4 114071271409653902 62002747305694914 217794649865128538 82965863929807042) (.w4 45957951865161626 293230025226913358 177408595864527118 217831496489833042))))))))
def a10 : List (Nat × Nat) := [(7,779196957871824913),(283,51177427968751421723182338044718071813),(74,779196957871841311),(1799,70729724454798125612376202),(67,56523923674047407228051487),(1547,721300522101348540499545444044898850613842040347906543099621187424433111625642455362455459761740357651923827108626939909)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 173464243753654317 300263433558495922 9786321509356202 165862705626415110) (.w4 117024108582338858 132509402775355422 112660400240534122 32270716749941054)) (.seq (.w4 116325802871161618 72411651878358126 207519653628544610 71150035288528894) (.w4 217794752982229258 112660649443264830 27800943306412970 168120093153231770))) (.seq (.seq (.w4 9781382296834674 165862705626415110 1059102455038250 309978361968661414) (.w4 299102638112440622 168397810190065930 45951256163295499 191195436348282378)) (.seq (.w4 57494848251693806 116041475811770850 9503347638345086 164877379986849830) (.w4 10629251797683302 300263433572778206 13304758718239402 10486233520341458)))) (.seq (.seq (.seq (.w4 117173040816654362 132509407059836958 217194017053680234 18369641709897070) (.w4 32300230701157486 165582703937918914 67067753663926886 40042661101767958)) (.seq (.w4 9086508079449190 111117313135548170 211404889461566 297591139350938802) (.w4 132509407059840258 55106360115041190 292672534342995218 175013073384833210))) (.seq (.seq (.w4 117451767124136810 117589721381412262 23996465574516406 116748659357713062) (.w4 164877526173549286 14430886265031782 43277767678427666 211512116052086)) (.seq (.w4 70159577132631218 29065845707966018 219061441879147302 168120093153231070) (.seq (.w4 10629251790738034 165864187351731458 18406827812523702 115899394088572577) (.w4 110832707211560602 116041450179466714 203898837299565158 207554906675943397)))))) (.seq (.seq (.seq (.seq (.w4 205406912065241481 79874857679265146 165582695358991630 79913168802615910) (.w4 291264283092126993 111960256182684398 111401824730153354 111680250192794538)) (.seq (.w4 46796204885475738 166145735621541890 297591139360117358 205130230232059118) (.w4 42291621697098318 132509407059840258 292704080824050282 292636058115053321))) (.seq (.seq (.w4 37093319944505946 110693451242346046 204564376965682894 111680245897826894) (.w4 43277217908331326 166145735621541890 57493490937565806 211512317905238)) (.seq (.w4 116749381003445426 297591139327085806 165727852358339842 292916141613059766) (.w4 196827598731151962 117169093843817390 219061441852019306 132509402719518942)))) (.seq (.seq (.seq (.w4 218081677290607526 93522906537598378 168256733407808102 132509407059840258) (.w4 56648747305374630 40997506447776782 200624298440854746 165862705741630738)) (.seq (.w4 165726546822499554 178001206748319414 26395041544085549 267197833416086466) (.w4 59327506661580206 196827620405873886 165441957868147562 5282790608145494))) (.seq (.seq (.w4 41448369323836314 42291621702336630 105625574571442474 28359491091498562) (.w4 116038619720517218 70607223724114 168115991568523606 10629251790738034)) (.seq (.w4 309979719147393638 302802759041515550 265504856036805358 250163323053874366) (.seq (.w4 115904071310448934 174729189077098482 208502874650645330 111117295944401158) (.w4 43277217908331326 13299991153673522 63543296006881286 297591139355133898))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116038924611947758 300263433560856658 166145735496371458 18366566609392238) (.w4 165727852204854522 9258809341185718 98454761563950353 17945530965761354)) (.seq (.w4 265501415676644462 250163323053872838 114071297198331618 59465125798942862) (.w4 9221687833075118 165441957859365802 173321607890276962 32440560162504854))) (.seq (.seq (.w4 13299819391419426 63543296006881286 56368587524605850 28359490922815754) (.w4 116038619720517218 70607223724114 168115991568523606 10629251790738034)) (.seq (.w4 309979719147393638 39623191815356446 93522906676797574 219061441987936778) (.w4 173321607951355130 7816065247022334 166145735621541890 42291621702341230)))) (.seq (.seq (.seq (.w4 165864187351731458 10490344092536502 267196858571587863 93522906537331986) (.w4 173323626679700070 300263433592181422 72977453780898474 165721968375825986)) (.seq (.w4 176986851395703402 27235545227236187 116044435201138822 173323626526872410) (.w4 7816065247022334 165862705866670082 10490008951132842 132509402637602030))) (.seq (.seq (.w4 9790715107152806 297737413235872603 56507834679101926 177263996995438794) (.w4 117553709249270694 178667553684398034 116323118450934158 189792622751583342)) (.seq (.w4 116748659420372386 165160847965492122 165721946689835618 237820630778711734) (.seq (.w4 115905205341068317 237784033403538658 272827925548698382 117026612598215254) (.w4 177405009569317166 300263433567010966 13304758718239402 63543296006881286)))))) (.seq (.seq (.seq (.seq (.w4 29071373106218906 168395125841264918 165718424859775662 176986851395703402) (.w4 54400594897834843 277892022759917658 32448037795202658 166004938003644418)) (.seq (.w4 297591139329704234 297030066236361446 9782142459912370 174308441056154282) (.w4 176977423928071082 10635140159705702 178673682712789291 116323118382645646))) (.seq (.seq (.w4 189792622751583342 116748659420372386 297030066236358954 70866644978180230) (.w4 52988551384989974 14426913271252326 42300825808207878 117028356357693782)) (.seq (.w4 168116219093650690 176279105250857902 165582695359386538 166145671071863398) (.seq (.w4 1091040093474486 176986194248802317 29101519583515562 228771757374114521) (.w4 98173462748662250 70864716428020914 10629638424825330 297453739251666182))))) (.seq (.seq (.seq (.w4 177123530017544214 97782500496708202 15137051742242181 126882926785004742) (.w4 296471162322357906 91553028430697338 56794867525683510 97751177454095518)) (.seq (.w4 111394609066483974 216951977384809130 70864763518521962 18233422631209346) (.w4 1059111027805798 176982796946575974 26960589103669866 222998552559289242))) (.seq (.seq (.w4 126875741303676482 188803354381454242 97744416975429886 56507830405499622) (.w4 189786781596981926 168119977304721498 216951973086827410 85640924285178474)) (.seq (.w4 10629638424825330 132509402899221766 296498735969670058 104782549833553453) (.seq (.w4 97610517271087594 74803699542985394 296467520230328394 177404734476323202) (.w4 79794862 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2114,295782386294863),(1474,128152926096217569066557575),(1777,128152889202729421647454343),(1549,479154295732759790166761648246004109279248),(1795,8043735281523552903306),(633,1977205594969399375),(7,95116816146463),(206,415988659132281710466186870801),(694,77077691825933998525308959),(608,2542565379368358228383054787122497211792424991)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165865750875670913 10629638424825330 132509402899221766 85673978413388714) (.w4 74664207595014869 296502193501309690 64114707259659369 119277317109647286)) (.seq (.w4 287884955607435738 89441248766528002 222022147571912342 111680327365369222) (.w4 71005058625245874 309977898199485938 93240340559759850 70607318879602))) (.seq (.seq (.w4 165018194863398466 216951895633628774 165864535407919134 285352620371971766) (.w4 104078561774341786 132509402775491494 97569453995134130 74101257658502082)) (.seq (.w4 131099279039990682 176279092284688894 165865750810266802 129697513408628706) (.w4 165727852313116974 1060932248997558 75649417423391231 32445940887291874)))) (.seq (.seq (.seq (.w4 238483545931186918 131527985454193606 70161127632470330 131097526876440130) (.w4 297168935456283130 168113543448037886 125613270178140846 10629638347365582)) (.seq (.w4 132509402611518726 288486126586631082 288444126028962149 90010568158153178) (.w4 176560588809635810 165865750875540566 10629638424825330 85642693995465990))) (.seq (.seq (.w4 176981435472871454 493583095927722 55522251479516042 101688133301109434) (.w4 131100387165149830 266069807517475182 176419821264374174 125608545665880654)) (.seq (.w4 28368063678323918 10629638262951502 56789992542637214 272117658233938190) (.seq (.w4 216951977384681654 176981293670142570 132509402611520426 266069957877602595) (.w4 228809377074451114 131102706507915277 129697513408631698 74670697347219758)))))) (.seq (.seq (.seq (.seq (.w4 294642236243774222 165865750875673258 177118161429924402 189120043843523494) (.w4 238480651123229593 126876497191568042 111402348708040338 85642693733187898)) (.seq (.w4 91840340157335498 165865750875673258 259453393111813786 309977897967750758) (.w4 176982796946575974 282114932475133982 274086801938910578 98448181918109130))) (.seq (.seq (.w4 125615116934518014 117305020934986958 56367977693913706 165722294601720118) (.w4 1062152011584170 132509407070458790 192599663194315043 228487752619327502)) (.seq (.w4 186131094343583210 165301220371012218 173600235354002018 131387097713513643) (.w4 186128861226272258 238907184598418846 114780224404914682 259454698866152370)))) (.seq (.seq (.seq (.w4 28368063678316858 10629638262951502 168113732581002398 1059544964077590) (.w4 132509402775360426 32440787963912199 238487308322541078 131097526651920398)) (.seq (.w4 125608545634557958 28368063678323918 165722350430522958 299139251698991406) (.w4 216951977384675890 165864535407919134 183596062106422966 168255539515170294))) (.seq (.seq (.w4 299139251732024134 55527577140923354 79174026377105042 56789941095306134) (.w4 18228118349619470 86630811154976398 294642236243773514 165865750875673258)) (.seq (.w4 288448390905530930 129697513408630322 165727852313116974 176977423984037558) (.seq (.w4 119283785520155611 121107441360117746 55521495557021662 101685856968445582) (.w4 288444126217050382 79167115890853866 56789301039925402 297733625055217218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 28361406644166966 168114831897988686 216951977392411546 259453393051652714) (.w4 309977897967750758 176982796946575974 93528841078800414 82968131749060595)) (.seq (.w4 297733624854683074 297451312397492406 165865750875673258 219061832733622586) (.w4 129697513408626914 165727852313116974 1060932248997558 268042382863015363))) (.seq (.seq (.w4 121111293966354750 35680593531707378 56371164645623566 281967800588763302) (.w4 70375187087378 32440985381438378 168111645004202890 216951887187612242)) (.seq (.w4 85639639995322986 117305020934980102 177122172961226782 73085778358768550) (.w4 207524206251281346 70866387207915610 10629638424825330 132509402899221766)))) (.seq (.seq (.seq (.w4 222189342118056874 190074621688748409 176977488257155998 165723445721240490) (.w4 267999807820467894 238902331242512390 86204694746827934 124201720405888666)) (.seq (.w4 119277561929865386 168118989590302286 11052954656903762 85639640226663922) (.w4 117305020934980102 177125965385245290 176981435472871454 113647568666139987))) (.seq (.seq (.w4 86204694746833318 81141941669793434 111680327616630078 18233422631207226) (.w4 309977897967750758 57499100283210870 216951895869689202 165864535407919134)) (.seq (.w4 63551756247600822 299140999737843678 216951977384681654 129690151727993450) (.seq (.w4 121114068504477998 177122172961234258 258154518860202014 131381978045811302) (.w4 222020360812430922 90010422318932222 111117377501465318 117305252752724654)))))) (.seq (.seq (.seq (.seq (.w4 264097592771682922 288023202116212758 129692209122706066 177122172961226782) (.w4 13690112857801006 228488727537189290 197956041446464126 222157593666067078)) (.seq (.w4 124201540099186870 165301220371010218 11052954656903778 10629638200166786) (.w4 288023202250427654 176981435472871454 200348942821331882 70159362426996766))) (.seq (.seq (.w4 68611997527377870 57493830504351834 256779552807259506 216951977332118186) (.w4 129697513408631402 165727852313116974 1060932248997558 83388853860342915)) (.seq (.w4 177690105006198350 74522851655753934 168257046939767466 85642191350077462) (.seq (.w4 129697513408628706 165727852313116974 1060932248997558 20901031027181283) (.w4 112805029156952002 56367591213438282 165582703837644514 259453393051651174))))) (.seq (.seq (.seq (.w4 22870720467242246 165722350589906454 216949834119184686 165864535407919134) (.w4 78684932378294 213998731975791222 191795078323831550 93669919141465005)) (.seq (.w4 99153093279288454 131520155918861206 75227977861636098 71007914880992994) (.w4 177263997028469478 125608545666537494 117305252769242318 256779419438621290))) (.seq (.seq (.w4 132509402611519078 85644162595492778 213991361812137699 22875899933426258) (.w4 44404088648147235 261566422672410026 14853309237630406 20759963007385698)) (.seq (.w4 492982803045830 175575370400071686 268879961523159974 26957081112287962) (.seq (.w4 298437776335900018 294637400325295274 256779419438614242 165019736807375366) (.w4 166004920698212950 239178354 0 0))))))))
def a12 : List (Nat × Nat) := [(2106,5071199159347147396088669075226759),(742,75868766136895164866060319),(639,8670956098078699380767),(1662,1064701280236852787415199367214),(1625,92723673281047295269134544406477783175),(608,95116815941663),(2044,124527661378477415317348505),(1362,31903764073586129249167127347149905925),(2120,3894502437997331448085481664020485),(1824,46593883510158466302796212422697442975536756007740782025817162754608920141829)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 165865750822853761 309977897968147662 129692209033841786 177122172961226782) (.w4 286443810581578030 17808998350130378 114356272636824670 175436436903894470)) (.seq (.w4 268885901663079618 121105431398652634 112244205134749210 165582703937917518) (.w4 112379221761397358 75649404400370482 259453393280503438 309977897967750758))) (.seq (.seq (.w4 634321572926054 42151910714311594 72973381997363790 78973763652538) (.w4 216951874305459098 165864535407919134 110838929549004470 294641463183874946)) (.seq (.w4 59326686239858546 166004920597678422 75649404347419750 259453393280503438) (.w4 212130613756178 32862218577183646 281969278113482778 165019835465269250)))) (.seq (.seq (.seq (.w4 221172603089655830 85639768834637990 10629638193484382 126879886185139462) (.w4 165718424915615258 199607693639618230 215687732304483194 234966998623526770)) (.seq (.w4 221172658973773390 56367591279365654 281967800616812966 493171788153794) (.w4 32581731429187590 165160478590698394 259453393195962978 85639640273718534))) (.seq (.seq (.w4 131099974742511206 1062152009096322 132509407070458790 86204694750600731) (.w4 112801898050686542 32302786450886294 168111473337769138 117312614433358138)) (.seq (.w4 129692209033847402 256779548358017326 176977424021131878 271134815182721962) (.seq (.w4 56508848459647707 215261920547511638 168113023812831482 165865750810530482) (.w4 125616044647057510 119284481155865806 85639086055038222 176981435472871454)))))) (.seq (.seq (.seq (.seq (.w4 52847611026838442 175575473665147466 262413028407612282 237219966735287726) (.w4 211108399350862 165441949136913022 166004929288409698 261526128177386098)) (.seq (.w4 227085922545900834 71002287970902 231443205487001606 26959911317477446) (.w4 165723445721502286 28785886732161642 22628905084719998 73260431894185937))) (.seq (.seq (.w4 75652161753516282 259453393280503438 261704999870205190 1058144660164198) (.w4 177123530139964006 299140548782759183 176279092358088774 131239406799721719)) (.seq (.w4 98873757259729414 75651461811997422 259453393280503438 309977897967750758) (.w4 176982796946575974 131489671181828126 74243034539689466 294641257208157378)))) (.seq (.seq (.seq (.w4 56368424348882082 128848677496100086 633965275059654 26959911317477866) (.w4 97745976215146006 176279092358090098 166004920698213298 85639098975982194)) (.seq (.w4 75651461811997422 259453393280503438 309977897967750758 176982796946575974) (.w4 234647561641459742 20626105845220358 166005925590794782 282392525848354711))) (.seq (.seq (.w4 115760593707278174 17809320504263574 126877412173352394 105631965543604118) (.w4 299140999737837594 168395813030273206 98448486618956090 125616044647057510)) (.seq (.w4 117305020934986958 57499538401993322 176977424021129946 28820044606935978) (.seq (.w4 185847725391288225 72975448054502926 188801601981456266 57492142380092154) (.w4 176279092454034138 85639098975980646 75651461811997422 259453393280503438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309977897967750758 176982796946575974 56649073530077214 121106758414439738) (.w4 131241580048097142 23152031967808970 131099974803063098 259453393121123458)) (.seq (.w4 1062151975537926 176982779807334702 132509407059841962 121069749990132838) (.w4 131387239595581186 188662616804230754 222439532510255346 111817173862516706))) (.seq (.seq (.w4 122662180876391314 56508332830949678 70440841715845070 32445130272869094) (.w4 70159358342135810 124202927374931942 165019835589395090 165864535407925270)) (.seq (.w4 66366183644696246 176419817072953910 216951972943039902 132509402721620586) (.w4 63685536859362214 56789447075104326 112806711568467926 211461609024985122)))) (.seq (.seq (.seq (.w4 265786747626657026 59751217813986346 32440672085803502 299137533738156118) (.w4 56367595415478094 70441254015665738 165019835635533774 309977898061861466)) (.seq (.w4 112524683761095346 68610240807502486 132509402632097226 244496883636310950) (.w4 35685712886177214 165301220466295142 165721972548375146 287074692959112886))) (.seq (.seq (.w4 309132712825790485 113648247272442446 295487138138357762 92536885293293390) (.w4 56789296745089574 61293033804727882 66359553324943050 76072613485414966)) (.seq (.w4 119279026458922094 23152027673365962 176278834667523198 165441962154464150) (.seq (.w4 10629423723515142 216951977384809062 132509407070458790 32443523890184851) (.w4 296041309015711814 91411930264575986 56507830351496978 59885663220467394)))))) (.seq (.seq (.seq (.seq (.w4 176136606723279414 122657757115126442 216951973087478062 132509407070458790) (.w4 98590100517455635 73901477142082 287182706956377266 165017176909614154)) (.seq (.w4 177123530218607206 114071185441624682 70161123492530431 80855407350192994) (.w4 281975875155330438 211129965937602 32581740278644738 131239402285630362))) (.seq (.seq (.w4 75232955728333054 176560309644232606 166145671071732306 165864535407925270) (.w4 111957378614103734 15130295804266751 55522251281471982 124205886656417426)) (.seq (.w4 177123530139964006 3307376255474159 14707069680943158 165019736814977434) (.seq (.w4 290556183634742966 56365447927371258 168110988085100586 165160478587687826) (.w4 117309758365176410 165718716922667626 197987862830190262 66360532596236349))))) (.seq (.seq (.seq (.w4 70530094662602 175573850062525946 165718716922661498 197987862830190262) (.w4 14432264788181629 197948151578689906 131524541003143662 80998214884203142)) (.seq (.w4 177122172961230086 111957378797474726 76634974775052543 10630733553670586) (.w4 177122172961230086 233592463232930726 121106363302222193 205547868593920734))) (.seq (.seq (.w4 270855968592170082 164874090035746138 216947162858458214 131097677029772430) (.w4 287316456571212710 132509402765005738 55522882751070839 257620945347610874)) (.seq (.w4 28640755337724826 175999356756631526 56372856728261510 251999490290551526) (.seq (.w4 168113401748982942 165865750875542130 114071150980041870 132509402775490190) (.w4 75469734 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1877,215420307399721715249061445637),(1341,1332096328464208984563883499566),(2021,222848854403599195513947594757),(75,11610939423),(2039,67705159168760539471421488),(164,54710276519040308671356983),(452,2776749061923206873297697708364118850646966296),(107,735377187459836150596445126673),(575,39881403863896093384966685132929294368)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 56367342187520205 119278717468477198 176278834514821454 309979375535854486) (.w4 177123530218607278 265755056154546794 351944686116174 287319372967117218)) (.seq (.w4 80997927164774514 165864174572084034 177122172961230086 81033025855755174) (.w4 298857776755317109 131523192342257486 54537462564192258 124201231015023990))) (.seq (.seq (.w4 98448181720326118 267198881240125070 165019835539327230 216951908662841942) (.w4 132509402719785578 113092031723803562 105630482661606034 131246313136653890)) (.seq (.w4 55661678914506390 275916286205560354 165019835550733718 216951895777940054) (.w4 132509407070458790 248163797721222286 80857692228224558 176560554358546294)))) (.seq (.seq (.seq (.w4 132509402719785578 23160776664748970 13055495945259262 113368056419258001) (.w4 32448102352361718 100565540396925014 70441254015796802 168111804123251058)) (.seq (.w4 165721972547588690 216949842650931818 132509407070458790 272118216776261283) (.w4 70300525117245002 122661150131819178 216952247965385006 132509407070458790))) (.seq (.seq (.w4 3448113819716395 32862205678911542 165019736814977946 132509402719781166) (.w4 211643457944621994 131522625350344421 28078011572227662 122657851649492526)) (.seq (.w4 177122172961227054 276872686356337574 351901706027050 217229634019328002) (.seq (.w4 13026861491624182 125608670323346218 164879347219898018 216951891482579538) (.w4 122662180876391018 177122172961227054 275954532860105638 125611998759420273)))))) (.seq (.seq (.seq (.seq (.w4 117313116843737594 176982796946575974 28928225271980650 198374847971921562) (.w4 36248504139061774 165019835447313022 90286103216460398 125616637336289786)) (.seq (.w4 122662180876386798 216952247965385006 132509407070458790 2042267720515955) (.w4 206401003747219982 80854084344676502 276200389757310730 17381623242231242))) (.seq (.seq (.w4 165865750873445294 10629423723515142 267192593417835434 176981435472879266) (.w4 234969829106811251 175435371895920710 272545308084999038 276203374759579290)) (.seq (.w4 166004899234385394 23154767850573214 22448219962935550 232427964428780550) (.w4 309977898064740722 267192877020680786 98450930546712226 165864535407925270)))) (.seq (.seq (.seq (.w4 263961269403356854 165723436980569086 108866753362104938 111542149836251074) (.w4 192326043676380318 70019368204704270 194432630535430006 35958439017382306)) (.seq (.w4 70158323096552238 36248508270970906 232427964181447618 275924000000115058) (.w4 176560309644233918 111680267373449810 309977898112325654 165723797872904446))) (.seq (.seq (.w4 191868802522353334 234650434787412678 114352677693231942 191897285785493710) (.w4 36522673341926858 166004924995666338 216951977384809074 132509407070458790)) (.seq (.w4 52854787922430206 95914318719164238 282817736011353018 131523188016876126) (.seq (.w4 115758244228828822 352842330479794 165019835461735830 10629423589300246) (.w4 287037588593249422 165721972515734022 309979719188942518 32441651100418863))))))) (.seq (.seq (.seq (.seq (.seq (.w4 222435602598268570 74529105329722806 165020084707594922 216951977238007198) (.w4 117305252847751786 132509402727522922 229302487638807466 131523188016881966)) (.seq (.w4 258466057421131414 165865750875407242 165721972410616974 309979719188942518) (.w4 188385621738035575 128849184302238014 168114376577844022 10629423589300246))) (.seq (.seq (.w4 176982796946575974 3448113743830759 32862205678911542 105631978522084250) (.w4 28643912319698498 176282124570526214 117305020967883342 126877317527577194)) (.seq (.w4 176981435472876458 12603498027059455 177122172961230086 64359710483354534) (.w4 289006165417724534 66366507094581518 173747587226864818 165301211791823762)))) (.seq (.seq (.seq (.w4 10629423589560926 33854858676736614 32580735004116142 63543983162851494) (.w4 32439993475991106 176984012452598442 173779657612923818 201045445754164641)) (.seq (.w4 231731041372145566 70160599486894918 281968011044390466 70383777153138) (.w4 176133956697260970 165019736815243946 10630733553930838 80998326680754198))) (.seq (.seq (.w4 18229007406013250 177122172961230086 107138357845627814 107596689704029002) (.w4 56510115343835438 115758244228828822 229332710325816254 165865750875408146)) (.seq (.w4 127863459186937246 18229376883689726 177122172961230086 279963993545970598) (.seq (.w4 216387584434838666 89298174979804310 114349211542030926 89869972580802766) (.w4 106189658389939778 165441962154463914 10629423723515142 177124749944099502)))))) (.seq (.seq (.seq (.seq (.w4 132509402859377258 93385015676867494 63511127828007970 61719575822928878) (.w4 128847182835026530 176281549124603250 216951972943039902 245519020308632170)) (.seq (.w4 165721972410617366 309979719188942518 46804064780721291 114358033566598390) (.w4 299146549061943298 168112907757887310 165019736816030610 10629423538836058))) (.seq (.seq (.w4 165865750875673262 126882338398211634 165721972410617022 309979719188942518) (.w4 97043933683556379 68618349636028362 24562331818461022 109286664816631498)) (.seq (.w4 176141082256805526 122657782922679194 114775293895442734 309979723428200966) (.seq (.w4 165726546593123454 251394283285974710 181765904393636942 270851205513414434) (.w4 234822228133087650 230745075997413018 52713428559662238 173604792323609478))))) (.seq (.seq (.seq (.w4 173740431522332686 63684703501091750 166005251420787370 10629423538836082) (.w4 127865069991826094 267193993784264958 132509402719781382 63728357683172266)) (.seq (.w4 29203915977461233 80998326814969094 177123530134723394 131207826853532262) (.w4 24419266453250114 124207415721661398 125608670277082054 216951891482579534))) (.seq (.seq (.w4 127860332555080298 18229376883689726 177122172961230086 272652567638774694) (.w4 297457385456475750 128847711134094570 173744443292189474 281969278119643810)) (.seq (.w4 216951874305458550 127860332555080298 176981263748499710 112945878271202218) (.seq (.w4 71151156476420163 76918786476941226 216951968758171966 165718716922663530) (.w4 285245105610493622 66359458839594785 273843457917526286 0))))))))
def a14 : List (Nat × Nat) := [(714,15680817926382193533006),(1503,97022680205562776018878510),(255,87067354668222501413244617651619241989),(1363,1337047784655901657977909731368),(575,52291022670549122139193376),(1744,6678500551640662679585),(776,153542914265079218252980397),(452,428368059008550117957645615156),(1234,8600170040007833395266849723637812),(2064,10425715661585659847214848360833076),(2026,631406850764299212711417987130),(1945,1716565636179773397968287591211521345436720245053868736542)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 168118169262823949 166145671081694098 216951977382448542 132509407070458790) (.w4 75233362904843274 249324150976219906 775102265494686 1477805906919430)) (.seq (.w4 94373189719756274 165019736814981802 122657791464772182 165865750875537710) (.w4 126882338398211634 132509402775491494 56649120766594186 75228119634091406))) (.seq (.seq (.w4 29063161238064626 206391597662536510 70529818887094 18227448319909954) (.w4 245526008210592362 165726546698767894 82790772236291766 62137879787669062)) (.seq (.w4 83248571599620062 125612140470148778 216952247838245674 127860332555080298) (.w4 176981263748499710 83285452600316842 268319507023203101 13167556087060766)))) (.seq (.seq (.seq (.w4 232428423727880178 113653156266967546 125610517159283498 165019736815899306) (.w4 117309762612302422 127860332555084394 98449745246226686 165865750967683590)) (.seq (.w4 177120072689977662 281867405848416870 115765193604533617 122656189375519902) (.w4 117305227221467438 56368287100244582 216951874305466190 132509407070458790))) (.seq (.seq (.w4 286051266687704223 235390521041818634 257768400168229386 281974745600165914) (.w4 70817607778742 17382177392492554 131521723603684458 165582695347851946)) (.seq (.w4 309977898061861490 131099725742676802 216951895872571154 132509407070458790) (.seq (.w4 56650127065653067 251999541916142326 165865750875542186 132509402775490190) (.w4 60596964608938918 92823535517371034 56368286911892638 70538429407054)))))) (.seq (.seq (.seq (.seq (.w4 17382177392492554 117309762611778218 108865509063854598 267193001583120014) (.w4 108901032659718758 73960636147370069 125610516994266630 90291699532762134)) (.seq (.w4 267192065237388014 216956298129380250 127860332555080298 176981263748499710) (.w4 63722941718926250 73963629757007941 75649468837338054 177404983682862578))) (.seq (.seq (.w4 10629423515636402 176984012390601318 281866048669815722 199216343634876389) (.w4 101160483726493642 72256389586965 64818218629796850 165020089002300074)) (.seq (.w4 165722135756477018 177123530218607278 194958898306421354 28218397104079594) (.seq (.w4 65522115436446618 5287132919041394 176984012453254066 279614248856130474) (.w4 171494275500805781 65235118112443470 114349675569940046 279575022789271106))))) (.seq (.seq (.seq (.w4 168114398114552454 122657757115126674 176984012455744102 17385123678065578) (.w4 24559663714763554 301110959572321838 288302482282449102 251999417276107310)) (.seq (.w4 101122206928805642 176419829854966442 63687164643840686 98448164522101890) (.w4 117305227127101462 285213120850371178 127860332555078050 177122001236855038))) (.seq (.seq (.w4 285245105568944742 264379067964264085 65237308537374430 294643017981036110) (.w4 98454576947727110 168397788722827946 105625428637849622 122655369018934850)) (.seq (.w4 126882338398211634 176981435472876458 18234263519723822 177122172961230086) (.seq (.w4 264379380421071782 113652988755379746 176984012453515878 264414600113755050) (.w4 79589143532345317 251993962814933767 774067169598418 3025969819353090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 99294088359903302 105632188867482306 86766952988608458 165301220371141290) (.w4 10629423544078962 126882338398211634 114076494019889902 216951895912417042)) (.seq (.w4 132509407070458790 287316070175252395 168118620236614834 165865750873576366) (.w4 132509402620431774 235212684760650666 246541965664911814 176557526421276853))) (.seq (.seq (.w4 245944882317988758 79165324798664686 246505200792569422 168958823179162930) (.w4 193310480100822142 168114720349946362 166145671071601238 168392729201413382)) (.seq (.w4 127863459331512342 14429464698095870 71633648026522 287038108340263666) (.w4 131520847456570538 165723793624735658 121076007528107702 112808602439452258)))) (.seq (.seq (.seq (.w4 17381567467949646 56374132330137790 70300516568335942 79589143532342022) (.w4 242701800846465010 285208533849803070 114076494019889902 245519020308629266)) (.seq (.w4 165865750822850070 10629423723515142 176982796946575974 201891030282046999) (.w4 23999188502384274 176982779856098378 132509402775491478 282956724491879142))) (.seq (.seq (.w4 115758269998763670 126878271143221270 309977799440928398 176981435472876458) (.w4 178807603891832355 78464252976369298 20762793260160618 70375212915786)) (.seq (.w4 182748618649704318 165442301467624994 117309766907662946 112238471347642986) (.seq (.w4 165723797919567410 182786684938817206 124202961693906337 176560554539946950) (.w4 132509402775491494 101688995590671550 254845790945348002 211606590002630297)))))) (.seq (.seq (.seq (.seq (.w4 97046553433539362 56365439430232010 281967663160427522 32862205678911542) (.w4 164879347211371418 216951882892644946 122662180876391018 177122172961227054)) (.seq (.w4 238518730407744422 28503346686267033 238486647079109290 132509402620431774) (.w4 126875642633589674 131105605557066363 254809236364926894 10629423589300246))) (.seq (.seq (.w4 176982796946575974 282991437439241334 181341973942048257 94367133859514974) (.w4 131100984172284422 131239402306340374 267197399572488042 122658105007346762)) (.seq (.w4 165865750875537710 165723797919567410 285776555205299894 77477716116834382) (.seq (.w4 86485581314197654 18226035292573170 176419829846447178 10629423723515142) (.w4 112243208784384690 177123530135637526 182786251246211686 17385080840064497))))) (.seq (.seq (.seq (.w4 122662180876386822 56649121992474926 79166570496460998 176984012455744170) (.w4 77374478089524138 92819249112749665 267194131105648274 55245032626782890)) (.seq (.w4 1478604950274966 2043053667980722 211198604542970 113653839272017922) (.w4 96062422078786738 56507830351890982 168113337243207882 165019736814982062))) (.seq (.seq (.w4 166145671071339094 10629423723515142 216951977384809062 132509407070458790) (.w4 77374306160675982 221734359074934077 272545303917959610 165441957859496526)) (.seq (.w4 176981293739348578 112523665806136234 32439993252642930 5841608642068902) (.seq (.w4 288970256239886354 131521830882707166 175431012475537214 187119482559730550) (.w4 155685518 0 0 0))))))))
def a15 : List (Nat × Nat) := [(773,347118423575020507200543476148386520227872),(533,1332100558302440385245985636382),(2039,8264789937592839290945),(705,128155029034052469745066119),(113,1084491998485286182098947858486),(901,779196957804994612),(392,6383181506378210066497),(1503,664301635317655797779380438922180382277680),(1810,132386786208776961068884103),(2010,8884311956156335754866676787167297),(1298,8884151020624911336179181348634656),(549,132685991884183890439921696),(234,6511111561391879269836602380386334),(1187,14355916245493630695545888238780208623594921853397273704155121611164061349196879458758416754333679229754664976396)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 7952675368407693 16256212883932634 32440985350897670 168114342218236822) (.w4 165441962165080978 216951977342341746 176981293689934442 112523665806136234)) (.seq (.w4 3455565512082335 8233145216729142 221738047221629150 80150173675627130) (.w4 178666346809458702 13166452237598798 165160474142900278 112523524071952986))) (.seq (.seq (.w4 132509402719781294 10635140201124778 232429656604442703 228490771992482882) (.w4 35819148930122294 70461105177498 165301220247797838 10630742143996510)) (.seq (.w4 177122172961230086 26110229615023014 77340826971082262 36382214849201055) (.w4 310543403635381938 165441957859365782 132509402721620590 248162350460638118)))) (.seq (.seq (.seq (.w4 36106662810420770 70383778332770 131244680775663778 80152450003045694) (.w4 131100803776978602 32581284768711162 177261226838264958 309977898112325654)) (.seq (.w4 176981293594512798 77374478089393066 93662553052093869 112801919525391730) (.w4 165582704031111606 10629423589300246 176982796946575974 221738047361093142))) (.seq (.seq (.w4 21181011330275966 164877607827084362 168251991752905302 165722324699122806) (.w4 77335840629784690 281969278113482398 176984012452598442 21220220235748266)) (.seq (.w4 263953642645685129 2468869854925782 3448521617376162 21040892312223754) (.seq (.w4 113087633666413142 117305239975693430 176982796946575974 61722314665075306) (.w4 182751638217098850 17803376034257334 21183446645935562 236792544347752206)))))) (.seq (.seq (.seq (.seq (.w4 165019835453087566 309977898112062046 216951972943039902 127863880188367466) (.w4 132509402682560078 19390023012258726 57493263566708441 26951712316657138)) (.seq (.w4 55240432724282502 2468869730409806 124201377033556950 165160572998322406) (.w4 117309758365176410 113082896277774954 128849072685255798 176981435472873622))) (.seq (.seq (.w4 14425685003015082 19351406829699994 251294011911078907 212925210362410) (.w4 204430219123820098 310544241122675870 5278285059394878 168114363684814850)) (.seq (.w4 165441957859365782 165865750875537710 77339182011976822 177123530139964006) (.w4 251294011911078439 212925210362410 204430219123820098 310544241122675870)))) (.seq (.seq (.seq (.w4 21180994149876298 164879351506341182 168251991752905302 126878271143221270) (.w4 132509402682560078 63508439251620774 65519689853504494 131382141286286946)) (.seq (.w4 176281798246597374 165865750873051742 10629423723515142 176982796946575974) (.w4 104781569662225942 297739100951348966 56507834671106598 168113324358174922))) (.seq (.seq (.w4 168257051234735022 85784560973583026 127860332555079246 132509402775491494) (.w4 185281726116042559 205269116663041394 165301216079060546 165865750728741470)) (.seq (.w4 165722324699122806 6690436078046902 38914162510069762 131344449659273226) (.seq (.w4 206676534361266678 286615900289699470 270852755963186842 189793271239089538) (.w4 56648576446957774 297176391714015790 249323992081309834 97039685934320798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33708146784536522 48492669708599718 70383777285058 265220426037920350) (.w4 176279113832923738 165582699642950226 117308104755450478 165865750875546218)) (.seq (.w4 128847788490034294 176981293594512798 112101453341070250 21218536472123198) (.w4 131380199931322489 194997792584699250 287319596140528446 79311366718562154))) (.seq (.seq (.w4 56648778293774414 297176391502334510 177263997197164682 168261127103517586) (.w4 128847788526344214 127860332555077782 23718057115451942 23999746843807038)) (.seq (.w4 165723797872902746 281938166549778102 186969755525909486 237356782822557006) (.w4 165723428544122518 165864535407925270 121072704745967286 72368300301478)))) (.seq (.seq (.seq (.w4 64818218414707758 165020089002300074 122657782922678874 176982796946575974) (.w4 65516146434020399 66365878921561698 121112273368319666 59604265552911526)) (.seq (.w4 20058371467445826 189787971291120722 23855624921353534 19357793517109850) (.w4 127862368375343494 165582703948403598 168256724662685086 165864535407925270))) (.seq (.seq (.w4 77374306240892598 267192146805333701 110697909526798366 10629423599129486) (.w4 131242769712353966 112663827650780106 165723797872902914 63544795075907254)) (.seq (.w4 5427869091333826 204852242606660274 165020110477790578 165864187504824922) (.seq (.w4 93246743442853558 251293036836882754 165438736539517478 112243208784384686) (.w4 122654617435573378 177122172961227054 19390460959200166 86061959840473061)))))) (.seq (.seq (.seq (.seq (.w4 104780050147118218 281976686872954854 112098000085518638 165019835460295094) (.w4 309977898112062046 113087633714516658 62139473093919370 132509402620431774)) (.seq (.w4 113646709570212778 71145314029505666 77056298446430422 101410316512365698) (.w4 101545321395459514 93101033337062978 38917924974037318 10629423591392998))) (.seq (.seq (.w4 216951977384809062 132509407070458790 77338679500803190 196682282974348371) (.w4 121108618204225510 83389510994037134 117307211324132486 112660683812708970)) (.seq (.w4 165723523111525958 56930682989650282 177260054414953006 177123530218607278) (.seq (.w4 126878271112155754 271238840281926778 131520009676195322 168114110540746390) (.w4 176984012453253714 22873885723923370 17383345524089095 176279105250856046))))) (.seq (.seq (.seq (.w4 271310737043035050 271271584136763425 131378460415296514 7532004873273578) (.w4 62420772140024574 297451196445558490 74803884246114518 300969917071820370)) (.seq (.w4 251999417423569150 177263997026894930 117309745432171094 165718716922667626) (.w4 177123530218607278 126878271112155754 32265257909685370 276198319744811502))) (.seq (.seq (.w4 20902985328951306 198511024306594082 22871029536195358 165865750883928214) (.w4 10629423723515142 176982796946575974 205514278647303310 70375430094962)) (.seq (.w4 19070558904196438 164874665566606858 273629560765092454 168394979821949738) (.seq (.w4 125578657999816290 185144166719757994 184581225596788214 105630509551919254) (.w4 293087539691064134 252031032658567374 0 0))))))))
def a16 : List (Nat × Nat) := [(234,705649398217243856214583025669),(1833,1020128788623784585933855367321),(549,779196957804994592),(162,193138293350051588424656420869),(1311,10304620391125302280733849451602077),(1790,15586038968498281255065140198954375164675649336563079380811519395246429495229373983292828176607477765)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122658130769550329 165865750875673262 2888513787464846 121104993378176318) (.w4 22873743859843406 309977898029875546 177123530026454550 236337330495623782)) (.seq (.w4 272117576606485682 279858220050484886 94225636152512154 127863476625678354) (.w4 177404987977568938 10629423589560942 111258046365897394 11755276108766634))) (.seq (.seq (.w4 165727852313118870 127900593629236918 56789674707459629 285910421709064202) (.w4 83393148842346470 57495166090943518 11759734385871458 112240507151516006)) (.seq (.w4 117308104757284374 165718716922667626 177123530218607282 63793139707220586) (.w4 271840959255743350 273666260226613386 168397539554560010 216350914862188878)))) (.seq (.seq (.seq (.w4 56368106698120958 176275656286864974 64952358929896342 117308697339431438) (.w4 220615472928988586 122661437790423582 165865750875406638 132509402728697446)) (.seq (.w4 60132874129707946 230600296916389018 297173677083002442 172758048135782606) (.w4 176136606869424138 168257051234472878 65797333725416166 286193683365824098))) (.seq (.seq (.w4 220614167281077510 56508994295629510 168111254224707510 126878803719165974) (.w4 176982796946575974 47505712186171327 248331304646149370 239332209996922986)) (.seq (.w4 17663643829076318 286196097226317798 216950246511022682 122662180876391018) (.seq (.w4 267195526979715374 132509402728700030 210024251994477478 775424177281222) (.w4 2463002686455814 166145666776371798 56655427126854907 183031382155920966)))))) (.seq (.seq (.seq (.seq (.w4 124203000363949882 111957211021905394 111680327470744826 216951972943039902) (.w4 11895807547740778 131098059443735922 267199581473017094 132509402728700030)) (.seq (.w4 2040737646351270 113652761242435590 183031386433986814 125610508378245494) (.w4 35678321296351194 164879347211374222 122657791465165394 165865750875537710))) (.seq (.seq (.w4 121104971760995942 126881578362412998 177122172961230086 44865372544111526) (.w4 171493845859506089 89300223707645518 276206041894553974 122658105007346606)) (.seq (.w4 165722264572199214 177123530218605286 2436443802374762 244953600631570518) (.w4 165301220371144258 131524347775846891 74301003727966 267195260573784782)))) (.seq (.seq (.seq (.w4 121107604575950974 175856854128336838 129690963537628350 56368424404848150) (.w4 91551469351018702 216951973098233994 132509407070458790 2462959910165199)) (.seq (.w4 131343315922391638 96616339722017486 297170000591259214 168113655103037578) (.w4 216951973037151150 121104971760995942 126881578362412998 173609151716592902))) (.seq (.seq (.w4 177119497308413926 241474389511705194 73751038203025 131384426338654122) (.w4 96620299681858650 56790473567443198 56368158015294242 295487301348171910)) (.seq (.w4 176419821265031850 111680263077958234 216951972943039902 121104971760996970) (.seq (.w4 117311429154250694 175856854128337514 129690963537628350 177122172961230358) (.w4 175894044194050982 185287781913138873 165441962154460226 184022574870730427))))))) (.seq (.seq (.seq (.seq (.seq (.w4 88737226298034646 172336295142950478 93101024935876234 109992594301978962) (.w4 7811057514778258 179088456079835286 175854960139901526 114773751998385302)) (.seq (.w4 165022008850187514 122656129312952942 165865750875668782 121104971760995942) (.w4 126881578362412998 177122172961230086 249007106226983846 88599508278517326))) (.seq (.seq (.w4 88743522723891122 106189679917467214 109713640537784370 111678699626897338) (.w4 216951977238007198 286193378400997994 309977898163314090 129692157690318142)) (.seq (.w4 177122172961230358 245663845679207334 3030913477574706 93101024941479903) (.w4 131097062899259414 211168709772278 75439107676758 165018194863398466)))) (.seq (.seq (.seq (.w4 286193378401000082 267199581417308462 165723797872908414 234511080378011318) (.w4 179088469126218938 237217046165520582 113653839051161822 114349533713470034)) (.seq (.w4 267198855571374418 165721972511807614 309979719188942518 83108804817755715) (.w4 60735933602269826 277188953918871874 94929345069257590 88033117941598778))) (.seq (.seq (.w4 175853211887147574 66225305750544638 114357943327591742 176279113832928142) (.w4 122657791464117142 165865750875537710 165722264572205182 286230268028980918)) (.seq (.w4 131100980015992473 176980748225678354 239363327186375594 85502025198931609) (.seq (.w4 211320016799991930 253118926388008586 279160945180214974 119277042421408338) (.w4 176419821265032078 59605013025985198 65235049311438530 63549476702717518)))))) (.seq (.seq (.seq (.seq (.w4 168119921633068610 126878803574590878 173608640613782118 168401138798367346) (.w4 165864535407925270 170932183423487670 171529197838734090 109712339006852749)) (.seq (.w4 131381286689639642 774260204312250 5418575837855750 105626953351364758) (.w4 63549476538220882 220614167270983234 65237059559034118 294639071077533262))) (.seq (.seq (.w4 165865750875414470 165722135720562278 10631081457159862 1766715646705819) (.w4 242138863749759074 8064611784397422 179089568666812426 131385839382632974)) (.seq (.w4 242139937611648046 113650587914800346 63549476538220882 294639071078843970) (.seq (.w4 10629423591399366 267195183463599718 165721972511807614 309979719188942518) (.w4 84659348274578423 129689919903701066 99574051645885974 294639071053678150))))) (.seq (.seq (.seq (.w4 176984012455485382 231059815373542314 173571610403083913 64253825353848010) (.w4 73252894344198 225399795654528666 165160826490657510 113650587914932826)) (.seq (.w4 5427853076398418 35684055148856386 297731889695757066 63549476538223546) (.w4 294639071078843970 10629423591399366 177123190916189798 165722264656879018))) (.seq (.seq (.w4 131061952625708726 41033733251995574 298578595298870774 84659348274618342) (.w4 5422325546948682 35684055148856386 213009884456227594 100278683886880842)) (.seq (.w4 56367097158240014 299146617755995294 129697749781389494 122657860148205694) (.seq (.w4 176982522147310854 165441962154464170 309978361968792166 218780094826250542) (.w4 117345020076040578 0 0 0))))))))
def a17 : List (Nat × Nat) := [(514,71118484953059762378225692182310019229),(634,2920929453418173183290328133804037),(12,82212268756401823091400709),(1454,47193313876147818027119998555367120901),(1218,125133083582033553714634782),(1720,23928700312745324530218243879155671045),(1653,1257824460501580217178849288365),(1541,11610939470),(833,775185688768039373953069936323664959228266067457929505689871939936261)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 204706368446467297 223563396650568794 177123513000858282 10635140190770098) (.w4 165721843750084010 6826015303865254 113652683738906634 216952127675372142)) (.seq (.w4 254947968165252359 129409325331062394 309979727723171066 165721843750084010) (.w4 353117336703910 166003335919764494 122694526327262902 45670519759641061))) (.seq (.seq (.w4 122656167891766878 113089304503587442 53135636891374182 113652683738906634) (.w4 216952127675372142 111259231687183775 213148886875965150 176277447317064062)) (.seq (.w4 220614167002289046 8097806656146574 234680876376850626 173322260775898270) (.w4 54963810071451670 120266100209290614 35403061199184342 120967412651463346)))) (.seq (.seq (.seq (.w4 111255005517647130 94510706016192222 176419821256510678 267199581462533034) (.w4 176982449036138622 494017916375766 6826015184716818 70529839464458)) (.seq (.w4 36380647186170886 132509411306314254 10630913990529854 120544023414211799) (.w4 52573842172218566 39478504096735502 120967584397460754 165864187515048858))) (.seq (.seq (.w4 176982522199347926 36521389015110570 112665648835271182 132507813693425042) (.w4 65796663504311283 64498871594324882 26813886887169102 193871372770940602)) (.seq (.w4 165301563979007190 267190446067356266 176982449036138622 8093524419871678) (.seq (.w4 234680876376850626 173322260775898270 116426117074589718 165723793569554842) (.w4 43600057998839478 179689974850459321 176981104887926105 297985684744639078)))))) (.seq (.seq (.seq (.seq (.w4 83811062241756770 64670205358973338 122653749825964406 113089304503583022) (.w4 176982522199347814 6826015366648746 234680876376851942 173322260775898270)) (.seq (.w4 12321394776840214 127726419845647674 226800066910948550 130957626668287478) (.w4 173459278822708122 237075750346235306 5278770357667302 48624928962052098))) (.seq (.seq (.w4 113652683738775558 56930734415221358 272121072772515650 272823364301293126) (.w4 165723797956793002 176986851395703402 50180368555345731 261001600006426238)) (.seq (.w4 175012394870179902 244820336501525614 165160822195952534 168119255796093530) (.w4 44122502047798186 120964951459823630 6835227959825394 234680876376850662)))) (.seq (.seq (.seq (.w4 113652142700434030 10629131582512554 176981435472876138 249460524683532047) (.w4 130678544002521946 12318166159267186 83811169407538958 35400960931597678)) (.seq (.w4 298157508169108738 88034075756005458 56790516533632566 64811604157597250) (.w4 8092614000576310 36521393260922170 272826856267777042 165864535399664798))) (.seq (.seq (.w4 173318541468308078 113089304503588886 47117275271729766 37788623361999453) (.w4 26677508629398858 34414183642631622 193166130550605198 83818114497977450)) (.seq (.w4 119137666237009062 178527464743969326 176277099347771742 165864183209857942) (.seq (.w4 216952127561863790 165721843750084010 61012310559493814 294213443918300982) (.w4 177405013627047090 270571070565684179 128713751145154382 125469771027515446))))))) (.seq (.seq (.seq (.seq (.seq (.w4 74663928535784342 114358187970463542 176419821264376750 216947162724242354) (.w4 165721843750084010 85499461007249078 90989554513646547 74529448701004510)) (.seq (.w4 99017999465779894 111957236896435294 248481328058666478 111680258794132394) (.w4 220614167025361514 41735900334592614 234540319277122070 132509415697486658))) (.seq (.seq (.w4 125467992953750039 74807870099885510 307865121993329102 176279113836208330) (.w4 113089304503588886 132509402765004090 26670360867345318 124064083884967242)) (.seq (.w4 193168217987419722 64953041880946898 171638345731081926 12318221866436942) (.w4 20618615525802322 178532661580988418 177404987977569198 166145666776633950)))) (.seq (.seq (.seq (.w4 267196742496223534 132509402715854974 178563297587303334 72270622339439001) (.w4 72417733544186670 176138981986343234 177123513001513902 220615472766456426)) (.seq (.w4 85502068041911438 88033525998228146 56368175206696642 57493821848232202) (.w4 17135311292240687 165722062748847397 168401615570931382 177404734567027626))) (.seq (.seq (.w4 63020590022465558 17103270750653729 267196742367643390 132509402715854974) (.w4 251147887348519846 176419816984873222 88036433723069022 75795712438240926)) (.seq (.w4 216955920060581834 256218780267484531 193165804208064846 12321000657979498) (.seq (.w4 165160826430095698 309979388466106970 113089304503583022 210897735616500326) (.w4 177405009445069186 88036678687069094 94934056864908866 168260736204998458)))))) (.seq (.seq (.seq (.seq (.w4 181484660268700330 107316155339835490 199926035537790950 54679913972436474) (.w4 111957236891978970 248481328058668034 100277193562457854 210895695422228934)) (.seq (.w4 114352003201303606 301820844529747522 297598406619373702 178530638768972118) (.w4 176279113832924142 166145671082611626 267196742496095334 132509402715854974))) (.seq (.seq (.w4 85501552535344038 116040617016069335 169243055411234914 220750334706653438) (.w4 113089304503585894 177264155992465542 41448627261475558 166145735621541890)) (.seq (.w4 100278147023180398 115619422521329218 309978361968792166 117416987592430502) (.w4 41309985494079286 5138454012433230 110978332135591162 292946239541676414)))) (.seq (.seq (.seq (.w4 12885634345014078 166009030827902106 37656359895894470 114356366891221002) (.w4 166147225857106098 220750145854442574 220611392608470842 56649736028359822)) (.seq (.w4 115619422400880894 309978361968792166 176415878476534694 277188498629362031) (.w4 116040595337972958 111259454925118474 94929345069258882 88033117941598778))) (.seq (.seq (.w4 297598488003282506 85501552600617646 176419821256512398 10635140190770090) (.w4 113089304503588886 47082090899640934 112945229832424663 174449423297090562)) (.seq (.w4 213148075121122358 65092383479496714 41448807594265226 214595946218550) (.seq (.w4 226807531580882946 42300602506610166 117167556247626070 176419821265031850) (.w4 166145671071863722 173464243660071530 113089304503588886 35099238))))))))
def a18 : List (Nat × Nat) := [(1377,1025080548338217752366588944414),(1276,5760902563401742291523984917929989),(334,8080543194131293331581),(121,3579024160511490138117),(1372,4158371871034116360035995103584280),(447,5172554252752873861578757956182033),(821,9408708767438381047933),(267,42207410926699027797086406551690936325)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47082090811297461 88736864417582294 94654338341347886 176279113736195238) (.w4 216947162734728086 60878359231367811 64811599862498890 46098744143876778)) (.seq (.w4 125468675657105442 165723797919567498 236545613860901482 226800053812928141) (.w4 173321625120740266 165726546570185938 42291621742580646 166147225857104394))) (.seq (.seq (.w4 223286589315845814 129411777754240378 39058177239359118 113089304503583798) (.w4 41448326504321638 168120093153232310 60873007579992690 115516914536875586)) (.seq (.w4 119840456044256165 54959627855924902 83812698444072466 94929345191156734) (.w4 114350938049415622 294502263479797314 85223767048397066 95211799343073638)))) (.seq (.seq (.seq (.w4 177263997025583454 166005272895755154 115617283511877934 267196742369739758) (.w4 132509402715854974 275221097487111078 126176293050451446 112944435228122546)) (.seq (.w4 173323282988602026 115482692067984698 113089304503588886 37652679179833958) (.w4 114350848100440643 218784588351212890 274514975826320394 94929345069258178))) (.seq (.seq (.w4 292946810772326478 176279113832931582 10630746449712022 248475564050813758) (.w4 220614167194438866 176981435472874638 301080835843490862 115055304131808386)) (.seq (.w4 56507834712916834 294220805666178518 114350143493184106 168112194936700930) (.seq (.w4 177404987977831342 267191760209379630 165722389216696446 173323282977985446) (.w4 132509415697486658 94792679209081659 114358187970463542 120965028796373586)))))) (.seq (.seq (.seq (.seq (.w4 175014550987801742 130957437702970478 236517511923176118 37648358426876822) (.w4 176279113720204502 165864543997989782 220614167194435886 176981435472874638)) (.seq (.w4 252560099497116987 64250058667137942 94788607702800298 56507830359492682) (.w4 177263997195985090 177405009452536722 130957437810966830 220614167146861230))) (.seq (.seq (.w4 176981435472874638 195978912201938966 246081489195173710 74522787206727246) (.w4 125469770889893302 176419821264376490 39477190042391466 113089304503586442)) (.seq (.w4 130818486949189654 47080733720908394 95211798255473574 98031243507859806) (.w4 216951973091150470 165721843750084010 186236060287831734 300264593194811614)))) (.seq (.seq (.seq (.w4 252560099497151834 111254992545323926 65097069361960874 39056935882131186) (.w4 168119998936712778 177123513000858542 10630750734324330 220614167194440510)) (.seq (.w4 176981435472874638 109427238059086550 126034035253910614 113089304503586306) (.w4 353117343519334 166003335919764494 56368587620683446 232675368443257098))) (.seq (.seq (.w4 218780369540975662 43981738692123178 187958418336056562 36530533019880546) (.w4 218357629992768354 111255005555006258 165301220381627290 173462362609226346)) (.seq (.w4 220614167025354042 3455303491456142 36662130790827238 132509411306314254) (.seq (.w4 105628662874837822 56509140541179458 56789567428435510 88736728027177230) (.w4 272824760378395326 176984012455479942 64214433091097514 65234778898369702))))))) (.seq (.seq (.seq (.seq (.seq (.w4 177264005789189710 220606337431311250 169663086078397582 216951968726457930) (.w4 187922685355168678 99721953054231598 56507834692470866 176279092262012734)) (.seq (.w4 58059605274104746 247912326484395598 224972863115037618 274511866270387514) (.w4 171913129255835014 39479427501855506 130960225203593390 165301594044697278))) (.seq (.seq (.w4 267190446201311850 47081747284170878 176982522199347926 36239905403900842) (.w4 234680872081752182 132509411288747166 193831817362215742 176981083246764390)) (.seq (.w4 169698270450618982 171492338304093557 63546199426144166 297598505183151694) (.w4 17103021639668402 36388717657398386 177123259521900106 166145671071339094)))) (.seq (.seq (.seq (.w4 267196742344581738 132509402715854974 121213055624090534 248620592280831138) (.w4 166145671071339094 113089304503591530 105628886055457382 36422446081181250)) (.seq (.w4 45676416807536073 126175004673246306 65237059304230374 293235643190019662) (.w4 166005281477959862 173464243660067442 165721843750084010 112943271236538038))) (.seq (.seq (.w4 168395297556990310 63544266630301154 216955920060582842 25403702936765451) (.w4 125189846377504746 165723428552381482 181660299779575478 294076005035872829)) (.seq (.w4 164034570090255286 46098513353183878 132372749758929259 162345660099664234) (.seq (.w4 159953054076178938 156434518080164274 153056715277275462 150523354584781034) (.w4 148975907930706086 146441842864623738 143908495057555506 141093663683710954)))))) (.seq (.seq (.seq (.seq (.w4 138564348850016142 136449176239279954 135608251705134874 205691943233327906) (.w4 111957047921149966 264664429855575766 133212106673946658 159111425097664098)) (.seq (.w4 15554441140836234 94929345069253342 91551464899806798 297168398555222558) (.w4 237079456905371786 36384130654870850 44684279286794266 70375239123734))) (.seq (.seq (.w4 42300697103110626 176278838955286870 165301211792479126 150383076671165034) (.w4 165159490715324102 168115965813396366 155444880447179878 173463891627938622)) (.seq (.w4 216947918527861682 165721843750084010 84657046121811638 27833731042969974) (.seq (.w4 89018615367800733 88314498425226826 81283499551951314 130537806574193710) (.w4 256213119493669214 125470033063254934 85218522762514054 165301220381493894))))) (.seq (.seq (.seq (.w4 309979388466106986 113089304503588886 47082090899640934 98732525938313863) (.w4 98307826650121798 111960067279885942 248620356183065062 165160856556346722)) (.seq (.w4 309979388466106970 220614167194435886 108440796805401742 132509402765004422) (.w4 98343212813583674 105773381792635265 56507834683689510 176560588735187410))) (.seq (.seq (.w4 293334802140566418 296187711667115642 96336578243398590 177405013739767838) (.w4 130818804776772202 176981435472876138 3032210519263263 307590909753628410)) (.seq (.w4 176982779799868302 165864187504694186 62565520097644214 106899127003317834) (.seq (.w4 299139251847891846 218778682745884286 64952496281687914 111256620302796358) (.w4 202351498150348470 0 0 0))))))))
def a19 : List (Nat × Nat) := [(672,68792701068571755014621017132929966104),(676,1869113702864707608),(334,869289846509723773),(296,1257823553696494509368064614573),(673,9371815279290961944593),(698,61662338022768695566524433),(626,611189671458511501710121277495384048893998),(1437,137916642487625692596407636544140531940475022408031028310679056091695842723400732353509198527201305834360023764156433)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 75367615999707585 83953221167812078 176560588809637510 165864543997334418) (.w4 35396915149472046 113089304503588886 85503425220645478 208787947790895750)) (.seq (.w4 121530624508763954 165303045745613270 220614167153803566 5283056889040014) (.w4 168120093153231070 4155799772795506 105625626091257862 281024200842741314))) (.seq (.seq (.w4 280953583888041029 208788086323479042 170647599864152134 213155307902536782) (.w4 56794077072394046 73966709422885630 111818234649712714 165160826490655642)) (.seq (.w4 47077014413578842 113089304503583726 301814436518105702 177404743165219502) (.w4 300263433556399014 132509411355202218 297591139360114446 72239953182657258)))) (.seq (.seq (.seq (.w4 38494385430142522 126033837546867442 248472110970508266 165301220228929786) (.w4 173318541468306534 113089304503583726 3030995092836966 168120093153230998)) (.seq (.w4 4155799772795506 88033525946187782 297591139360114602 113513242390009878) (.w4 218357827436611418 113789117694679958 98589919901062610 165160826490521938))) (.seq (.seq (.w4 220614167025357402 168257068404509838 300263433592176726 132509411355202218) (.w4 56368587515954846 210900600438333706 47079582594960106 66222883229828167)) (.seq (.w4 38495549319872998 85501024406934506 220614167194438278 176981435472874638) (.seq (.w4 297873571030730042 116856391184353114 7390507095758706 116047149555188042) (.w4 294501515988634214 298862054638818398 165301585369304074 113089304503587422)))))) (.seq (.seq (.seq (.seq (.w4 98589172697731758 70607158709522 166004937880576342 56368587553835462) (.w4 165721285307998474 176986851395703402 110837275813713942 65091442881659090)) (.seq (.w4 93662527332878986 232715632762621090 165301585453978514 47080282604900958) (.w4 300263433560855214 105628551079334570 165862705864181314 94789307709719650))) (.seq (.seq (.w4 113089304503591530 216952239344521830 11612631752021643 93669785827609490) (.w4 117169093891263062 309978361968792166 56508082715071398 168119255887975178)) (.seq (.w4 168399025519137706 165864187439025410 104256695709273782 274514975826320393) (.w4 94929345069258178 297311124850673226 177263997111044694 10631085751473042)))) (.seq (.seq (.seq (.w4 105628619687922962 165862705864181314 94789307709719650 113089304503591530) (.w4 216952239344521830 64953583104860419 111253339135347938 297311283597220090)) (.seq (.w4 117732198271357870 70529962149178 166004937880576342 117165249693679734) (.w4 85501621247742570 220614167281076870 176981435472874638 172620144340736022))) (.seq (.seq (.w4 192183626955824686 117448275250448506 115758239991666314 235666330901353522) (.w4 85220116278217966 297311390940727666 173321625120871022 98589172697731906)) (.seq (.w4 212723331566866 70159744694551730 117173040816655290 85501621247742570) (.seq (.w4 220614167281076870 176981435472874638 76357686580582422 54257890315536650) (.w4 235666330901353522 85220116278217966 166003314305206642 83955205512565362))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212723331566866 297591139343729842 117868851390385410 113089304503585150) (.w4 94795771633670166 176981435472880234 297880336678291815 168257076918951546)) (.seq (.w4 117729917712011954 105626583911564602 165862705864181314 267192730944996450) (.w4 66223609068591230 309977211039976670 85538609592734310 57499564098652165))) (.seq (.seq (.w4 227510608920512166 115899342522354726 60871070480933122 98588330795271838) (.w4 168256806534318418 47079582624451858 165864513933087630 220612633977752678)) (.seq (.w4 47115918092995726 75368642384168893 256213982791407386 122939631473855918) (.w4 176136306115939338 35400522914272154 220614167281077478 300263433597160590)))) (.seq (.seq (.seq (.w4 70162704013791914 122521065374157510 10630737859642682 115763204987753066) (.w4 218355383729687599 59885616022490450 165160826490521258 309977863631082074)) (.seq (.w4 3029307211324842 168120093153232026 56367221814268530 176978828387492106) (.w4 132509406915400294 122337233308293142 179514388004149322 122234234536658250))) (.seq (.seq (.w4 81278341289151878 122941138928733310 116182247849008554 177123264009675370) (.w4 70998122107570 166004937880576342 122521065374157370 10630737859642682)) (.seq (.w4 80051067317588586 45389444420934145 38354713147018074 81842206110320914) (.seq (.w4 123077375362927634 173323287273081902 113089304503587650 42291621742576998) (.w4 165723793503620506 216950882165915950 44409911476980954 123078680961030282)))))) (.seq (.seq (.seq (.seq (.w4 175010818525695030 218360009451181058 115759932209299806 173464243804115542) (.w4 267199581416260590 5277748260444286 168120093153232026 211233088672370)) (.seq (.w4 176978828387484850 132509406915400294 44409421850712086 112944515579874494) (.w4 311530739203514862 44406425026758662 293370238729521134 83810929005495698))) (.seq (.seq (.w4 254947117761108562 41452483971847170 69034424608294370 218357561387451970) (.w4 165160487026363502 35395570840048494 211233143590310 300263433558492338)) (.seq (.w4 122376535531786866 12322113109432394 116182247849008554 177123264009675370) (.w4 168115991573500594 165719829407011762 180254939142360758 123218276044965941)))) (.seq (.seq (.seq (.w4 180216031073734050 168260878050333594 121954447623001002 12314605497293718) (.w4 267191201980682842 70461191297150 168115991573504342 116183862705985558)) (.seq (.w4 309974642537465146 72239016801145446 87892646938084962 168395855927380410) (.w4 201044174290848187 192184232438071966 122794023430330398 173462362608702046))) (.seq (.seq (.w4 56085209829409178 175013730476951010 301818220418635030 177404743165219502) (.w4 87611678627794058 180218109866085106 211233143590310 111961961243804850)) (.seq (.w4 35400518619430982 168120093153230934 69035086119899762 56367591108839322) (.seq (.w4 121954095392956682 216950443936258966 116182247849008554 47082090786136682) (.w4 52144895268950630 52181028820163114 0 0))))))))
def a20 : List (Nat × Nat) := [(1483,1257824158269990197835347632266),(2116,680639175802544400286303299744419135348889),(334,106114483216519),(779,141300197597319),(315,85737802186077622981502943684356341765),(1280,869289844899029017),(622,1509933103441681292611801491384123669873632832476037206280282676789280),(370,86397276126968607606959169735024693108575626306363649950497277887004923093022)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 98589284315235785 122376745945205074 111962012892993610 2468702314106250) (.w4 118149497515350078 173464243804115542 267199581416260590 168260877991483518)) (.seq (.w4 3031269962748842 168120093153230998 52987791221920370 88033525946187782) (.w4 297591139326035866 165723793503620506 216950882165915950 26534472405060654))) (.seq (.seq (.w4 18510641196106382 54256344131636626 123218340578265454 122373808164771662) (.w4 113792935976572718 40885496758737050 165163025553096774 116179876925608538)) (.seq (.w4 113089304503591530 168397810190197122 20618611130045362 56368587541251226) (.w4 37230625607328010 165862869075427330 166004937926054570 47080441584618570)))) (.seq (.seq (.seq (.w4 176981435472871726 83812834739852290 41169110526658998 220614167106881802) (.w4 88040758739930254 47080428901041730 165859454451127206 180217701968055990)) (.seq (.w4 123076610980874507 98448882002234786 57494981354654438 277190813480585550) (.w4 177404987977434790 168397539612101734 267199581416260590 168120093153232178))) (.seq (.seq (.w4 59604553413628530 180217731895068354 220608497742846274 297591139347532942) (.w4 165723793503620506 216950882165915950 235666395445632591 84937679233945006)) (.seq (.w4 218778979120384450 60028260535704546 60454334216738070 227510480119072622) (.w4 176419816880803018 173323265797591638 309977863631082306 301814994989686186))))) (.seq (.seq (.seq (.seq (.w4 177404743165219502 168120093153230934 212723442324082 60870782714315954) (.w4 122521065374157370 10630737859642682 109711492988473962 121919350235008074)) (.seq (.w4 180217770555678050 220614167036234982 132509402775358606 113124376967586410) (.w4 55105794079921489 14149729165446570 121816592015229602 121951329390364650))) (.seq (.seq (.w4 168395813027910238 13300682658742682 69033965018218502 12604159471193486) (.w4 119987790583760654 214273197645693262 300263433556397166 165160508653638314)) (.seq (.w4 177126463633168406 122521443386985614 165723793469674090 35536294259297974) (.w4 71291429855497634 111680241602858094 116182247808507474 300263433556402794)))) (.seq (.seq (.seq (.w4 10630737859644826 166147225852121706 2570635760570990 17381116433466354) (.w4 111680241602862262 116182247808507474 300263433556402794 10630737859644826)) (.seq (.w4 166147225852121706 253229819122881134 57494672127366718 176135773624502595) (.w4 291682161023488918 183597506112328634 293515670586723754 122237421573049766))) (.seq (.seq (.w4 83390696348915210 119980463585037710 12596363947613610 176561718333079898) (.w4 273106140746421138 301821003551673486 177404743165219502 70997970321494)) (.seq (.w4 166004937880576342 72973678350107002 105626583886268174 165862869072938562) (.seq (.w4 258608856508471318 10631081415610982 23996538510805315 266912372663983346) (.w4 168397539731643334 300263433583793074 70162704013791914 198373250131099730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122936371720162698 100278464866883698 165862869072938562 121808852484167702) (.w4 309977863675773434 273106497198297702 250199520939807658 226801969497574825)) (.seq (.w4 48204185387994318 250164615752516406 198373241605522946 49474516493211762) (.w4 100276751091041762 218504032432491450 71288582444875862 173465613985582474))) (.seq (.seq (.w4 168120093153232078 121813362240198678 18229252192666106 113087977364195650) (.w4 176981130664545510 132509406915400294 122095829313558643 59892260308590298)) (.seq (.w4 115200499935939870 168256956745323406 300263433572778134 4156821975143082) (.w4 59604553298411526 297591139347531458 121955654506450330 18229252103675062)))) (.seq (.seq (.seq (.w4 116181341422030214 113087977364202090 165725112263573806 31986355711184566) (.w4 179795802884342526 122379370314402954 69739151468992010 123219422799273846)) (.seq (.w4 168260878050595726 32440620443833010 166145735621541890 56367505195471470) (.w4 216951900032803082 2893010627266538 17807009588120994 273110555927185730))) (.seq (.seq (.w4 267190446017942442 176981435472877682 118151567513914799 267053136020052218) (.w4 176419816919731602 300263433558496062 4156821975143082 70159495557873670)) (.seq (.w4 122521065374157370 2887294114271850 17807009588120994 273110555927185730) (.seq (.w4 267190446017942442 176981435472877682 80156942488866223 122095829313461670) (.w4 277889548927438230 68048647996900962 121811300706225582 2885674726133154)))))) (.seq (.seq (.seq (.seq (.w4 71291429967956290 60871053280610874 72088897783834 273104641928667402) (.w4 176982522109300122 165864187515704214 111679240876397166 113089192595497578)) (.seq (.w4 65520965254417819 165442301467233354 71713907589615286 41027617218955326) (.w4 35403104087641382 115900944576878658 165160822195948854 122515434908226138))) (.seq (.seq (.w4 168397810190197122 71633614869426 166004937880576342 216955920060581646) (.w4 176981435472879018 23862998390113890 113793125027745390 60026607044331242)) (.seq (.w4 165160843755198786 113092031713317470 70529962151322 166004937880576342) (.w4 92114775686842014 4158522904610370 132509376880115718 60066344009138478)))) (.seq (.seq (.seq (.w4 118579818672364797 206116758399159578 114074161791960926 176983960823203498) (.w4 122517045386351190 49470363183022230 221740994664662986 164875258246135926)) (.seq (.w4 218215797286175022 43282071320202430 216951968917815298 132509402765136498) (.w4 278027730975365095 118715720094911786 65937538576223514 165864531054368610))) (.seq (.seq (.w4 49470363183025562 218222557455779786 43282071320202430 215261422453068390) (.w4 70529959268958 166004937880576342 42291621697099934 173318541303026254)) (.seq (.w4 250307744685332502 276200948103054054 118434214999164034 35403104128271918) (.seq (.w4 118715720105793602 177260934721113310 113092031713448538 177123264009670042) (.w4 20618134551073458 70159727485322314 201045823822562882 68509021391490174))))))))
def a21 : List (Nat × Nat) := [(803,12953428103),(1423,123319621092651415387709575),(870,11611127943),(1529,41210956437657905190633022167204675616),(1855,41210956487181853622601209966336852000),(486,7831902776438200756465765504882448551290837711330132057129947034295352083994906787845)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 70529959266201 166004937880576342 42291621697099934 216952127561863758) (.w4 132509402853744042 25266267242730406 125046235527578754 249881109259556342)) (.seq (.w4 116745657276108130 65515746888584746 112527591500744602 165582703938050022) (.w4 122515434908226150 168397810190197122 20618280579568562 168120093153231770))) (.seq (.seq (.w4 132509411355203606 308852336480192626 40611194382524434 55667472819360622) (.w4 128148151117224894 59886247397887222 177264241838202566 309979362695517078)) (.seq (.w4 168260878000262286 3031269962748842 166145735621541890 42291621742580334) (.w4 215260309925987998 176981435472879018 297591139347536194 168678485330728982)))) (.seq (.seq (.seq (.w4 157979065636950266 63125571888812446 155871271772688750 235812815151760102) (.w4 153338181654483230 151930566260232222 146864184182247486 148271524702261434)) (.seq (.w4 148693698514718834 149115923864425270 147849303648310074 146723433805058222) (.w4 145597572551872718 144190240616812786 143064392248398114 141375593926431058))) (.seq (.seq (.w4 139546058115977602 138983159824060858 137575823470825946 136449957922804226) (.w4 295904720371257882 135178372871292634 42578070439528606 94929422371068910)) (.seq (.w4 134900982353304658 133774472395426350 297176151204502502 253403682621169842) (.seq (.w4 176277090800307914 165864178914759594 132649135200473266 165018761857274454) (.w4 161783152520531046 154603869832680370 44689291631202990 166145735621541890)))))) (.seq (.seq (.seq (.seq (.w4 63544794979045998 221736051381962306 176419730915524726 211512317251466) (.w4 111400342886876338 98449375814816334 132509402859374706 249883079681086374)) (.seq (.w4 177260655694646498 132509402775491494 168255406299882090 118015249604185435) (.w4 173318541333959590 168120093153230998 4155799772795506 135642375133921286))) (.seq (.seq (.w4 176981014621261369 5282945075450470 166145735621541890 211233057477230) (.w4 301922013760128178 249881714935138714 165158979601242178 3029595057361498)) (.seq (.w4 216951968917815298 165726546688414322 261952369461497526 165162308277437094) (.w4 118403408395702878 115902039914906754 122512308172037398 168397810190197122)))) (.seq (.seq (.seq (.w4 300263433558496178 4156821975143082 267196742374064134 262023419990315622) (.w4 261986801185262901 139967570520378118 176985545814122182 70529910772326)) (.seq (.w4 166004937880576342 297591139347531722 42291621697099934 173318541303026254) (.w4 215262208315693078 278033052308115291 99293912360099498 119563203126428142))) (.seq (.seq (.w4 206115981006671150 165160847966147502 122521443432862298 37225226734080686) (.w4 95774671947236734 4158522904610370 10630711964401670 111397224782304062)) (.seq (.w4 300263433593885506 166004937926054570 165721873805547494 118470000712552118) (.seq (.w4 94225636372190873 111824363452176890 122512308047516590 168397810190197122) (.w4 92118087215157930 216955920060582562 203614815367923826 126002867635297217))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165723793576107742 17386883502804662 116569672101204566 126038351588957150) (.w4 132509402775358942 49469319700750954 125890213939420379 203584407157411086)) (.seq (.w4 80158956828826594 176419842738817798 309979366990615126 59602418817110702) (.w4 105626583894918850 218216480301712962 43282071320202430 114071112508446562))) (.seq (.seq (.w4 300263433588249406 166004937926054570 308819447691022950 303363575357965586) (.w4 40611194448580134 128148151201631714 90286713184521462 215262208351082338)) (.seq (.w4 165723437131305902 168260878000267882 176982805569934250 168120093153230934) (.w4 52991708232094322 56368424289894406 98449375852437770 11755258043926642)))) (.seq (.seq (.seq (.w4 64393549225856246 92819249331115418 177263997179207242 177123513000858534) (.w4 168255406107730538 297591139350940218 210617046566246422 90287142645992618)) (.seq (.w4 28224053434288719 1203228699069026 122517384651148642 63544266630300114) (.w4 114074162007705154 3035315906482790 166145735621541890 165301220419506798))) (.seq (.seq (.w4 233839280872591030 28218757903355478 176977428326450038 16397427178410598) (.w4 12175083380606310 3035315667803334 166145735621541890 132509389879448174)) (.seq (.w4 297591139320927874 111256723367467030 228068911780501843 49474628165376962) (.seq (.w4 12180499425856442 37230355028449122 166145735621541890 293512075831087726) (.w4 297591139356316334 60277790613248022 228068701443786982 11751668440959750)))))) (.seq (.seq (.seq (.seq (.w4 176419842738815322 60870782789030494 225822381826967498 176556469779628410) (.w4 111397224782303822 300263433593885506 166004937926054570 165721873805544538)) (.seq (.w4 92858127181352630 11473642281174705 176982766992297186 132509402764612502) (.w4 26677391802862682 250026335073275130 116608673525074530 116745335128400022))) (.seq (.seq (.w4 176980872873970254 168255406386516582 300263433572782770 132509411355202218) (.w4 70159495577667230 297591139360115526 215261383702812694 115899767700228687)) (.seq (.w4 176133351087873398 165726546637427606 59851648261099190 127578909114566886) (.seq (.w4 267197064549698814 176139535932787278 132509402774836134 92114543807242858) (.w4 215299793780803138 80153631024683257 256216422289311678 117027183793606254))))) (.seq (.seq (.seq (.w4 165160843670786958 10635140190638682 5281055385260862 166145735621541890) (.w4 211233057477230 215263423785927858 216955920060582598 69737871575124559)) (.seq (.w4 128004763705350394 176560554529587270 10630742143734358 5277748258870078) (.w4 166145735621541890 42291621697098350 302940405230667722 267192954265999334))) (.seq (.seq (.w4 227507550971171430 297591139318434362 194815944780224534 176560554358278050) (.w4 99297162530229342 2465738686663902 10635140190641578 300263433558496062)) (.seq (.w4 132509411355202218 60870254351548534 92118087206638994 194329908015859266) (.seq (.w4 176983527167167709 165723441426403926 92858178923204278 93523653830838021) (.w4 84407658932274786 0 0 0))))))))
def a22 : List (Nat × Nat) := [(854,40047415445921894640076043889924333600),(1776,1257823553475133589830740844701),(895,673482905615631319657972113413),(888,2509112896619036744716295378456693116829401105),(1784,4549901952033445372397479243272705540498923536),(1529,74962293070083579544920118),(17,614085966895391321457993105425),(488,15643883910785930698887),(1380,614085966895391321459134619702),(659,5679748180695489082122634235478038),(599,1388529823285280239200657453180746248761623645076394995867998933352453)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 115900880119602145 309979719133498634 80157668339156750 79592184452417182) (.w4 70160599490955170 210620272292988482 111257028410936490 93528756232292703)) (.seq (.w4 118574935520773730 12174151483723078 111680598034942302 59604772536387342) (.w4 68752692022284894 56367505217885126 114074161932607754 115864567289680486))) (.seq (.seq (.w4 201046334757732870 194291583941675222 165441957870635238 5277748443812454) (.w4 166145735621541890 211233140576878 10629724236088498 178105389709988670)) (.seq (.w4 56367505217886182 291649190722478346 269868048991849650 80855441624337926) (.w4 118715750183668918 111253343416033802 227221231181045870 116745657277677638)))) (.seq (.seq (.seq (.w4 178105389786140202 70160599535392742 56365456469721466 42300696959188998) (.w4 176982779799871830 165723437131305550 132509415650038378 216952132135619686)) (.seq (.w4 212696421729504398 176134824315390430 212763276116693926 269162703667008733) (.w4 56226604499798794 75226826981443138 177123508706151918 111255430642860334))) (.seq (.seq (.w4 11755271813799338 309977893768203874 176981435472876138 95211790897940031) (.w4 238768358203264650 35537931650270478 165160847965490814 10630750734324314)) (.seq (.w4 110693773562549054 12604159205903450 165862705692348002 176981435472880234) (.seq (.w4 268494823435437631 1197160096537237 257485318884072599 54119725483101770) (.w4 259176277578424530 307581782950877250 56367341992086350 267191837552875422)))))) (.seq (.seq (.seq (.seq (.w4 177262261766914130 177123513000858522 10630724963734450 117167698026894146) (.w4 130678209064804970 165866021420730598 238800377232954278 91271196990709949)) (.seq (.w4 212727589182179398 125469766609344094 176279105250857902 132509407059841970) (.w4 99468665993101614 29203121224753545 126030951251777942 268460755555257098))) (.seq (.seq (.w4 216947162724504466 129558317805669786 165723793565094506 222444599468461750) (.w4 94648235189144238 201753681559750210 125469766609344094 177261901226777534)) (.seq (.w4 216947162734990226 129558317805669786 165723793565094506 99468665982095030) (.w4 96336952098097057 95210635354250826 168113964295325490 110696655448511398)))) (.seq (.seq (.seq (.w4 38076595624446182 99012806657122002 26254480260798466 40605022515694778) (.w4 53417034500348582 75226826783917246 35397177097788166 66361417532775322)) (.seq (.w4 176562465628424006 216952132001665938 129558317805669786 225817288062209166) (.w4 176981435473007206 174867521363024515 165156522821096842 55697232692712030))) (.seq (.seq (.w4 37365977311024865 70392366956658 164874059953537122 37406045008499286) (.w4 130963613842480349 73961477970526954 166005247126078594 12177531713819454)) (.seq (.w4 113086525699591426 132509402765004270 640441052402598 234546534134254726) (.seq (.w4 56368853838399458 120971252212112038 173323287273083562 117164330772534082) (.w4 125470921995657834 176981435472876138 4439997796752091 42715114059137026))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165723441426272846 301109589427650687 101970626338169102 94366210437089474) (.w4 61856009535168682 234542514246328678 86490567557054590 126034404508634606)) (.seq (.w4 267191262168028446 238764784695969326 117167912692158082 177263997086013714) (.w4 176419821264769946 165723437131305906 309978361969054314 216952132008345902))) (.seq (.seq (.w4 64218371524988046 103380719859731094 171912575307680298 86492393013711634) (.w4 96901113217884518 126034404508634606 267191262168028446 165160856555557778)) (.seq (.w4 216952127561863770 309977893766630810 127721721066622562 132509402775360106) (.w4 294177676525377810 207520894831496130 295907761216363150 254807617233554546)))) (.seq (.seq (.seq (.w4 77478403378580578 240029519447132222 125469766609346942 176560588687875006) (.w4 166005281485689746 173464243660067442 309977893776988182 127721721066622562)) (.seq (.w4 132509402775360106 103233229444847890 125475620787128274 111957228201119358) (.w4 216952217852781006 129558317805669470 165723793565094506 112104707763834550))) (.seq (.seq (.w4 78464618163667754 111536875715235466 56791504351595262 40604910991116350) (.w4 282679395142672766 18226035292048878 176279092366611114 166145671082611606)) (.seq (.w4 216952132008345902 309977893766630810 127721721066622562 132509402775360106) (.seq (.w4 267155468996253970 130959924678695842 254807222036401790 70300782960778662) (.w4 7952692494403138 211130128867878 3166707410468866 17387619127590998)))))) (.seq (.seq (.seq (.seq (.w4 165160856556213166 173464024761438810 117167358636529686 37369438922941034) (.w4 165866021420730322 17421665228755558 56508126708570509 113653147835375018)) (.seq (.w4 111958967874686446 70440253346611694 165160856556344206 122518604460003930) (.w4 129558317805672722 176982453344734350 70687554354745958 61434235345634898))) (.seq (.seq (.w4 267193757546776126 70442508105220442 176136542357622318 132509407059841958) (.w4 111397460907598442 35541684497520914 119841615855683082 277048770257813586)) (.seq (.w4 165160843670396330 309978361968661082 111256723419240470 102392606716364755) (.seq (.w4 129833964458417266 96899910375506270 176135417192843170 165160826491311002) (.w4 113092031713317466 168397539533589914 70159495562068054 43282299126875714))))) (.seq (.seq (.seq (.w4 168114883637477378 115197033840054898 132510966140180754 91973775313701978) (.w4 265360905919203598 176982766997016106 309978361968661398 56367221869972622)) (.seq (.w4 111259605357633802 39480312243330163 102394676961942018 176560554480047678) (.w4 132509402774836134 200519252126536510 115905462782727165 117446819210139202))) (.seq (.seq (.w4 254807320868620994 256216168924907754 165441957870636122 122515434908226150) (.w4 168254388400884938 71504767947442 166004937880576342 70159495567836518)) (.seq (.w4 4158522904610370 164877921165049862 216952127561862838 52003440564542579) (.seq (.w4 206821184500728810 165441957813753426 45389268076139326 113086143209478166) (.w4 206852967376293142 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1907,8397548993340656681771591181385758),(1829,2832368885888978390366876703451267215101403141),(395,376370345527823116507889672197),(1604,1116987826686189622),(920,918829443081887798),(500,37272395459323977298613482976406000016407235141649),(1424,180203239828669433414704933595305290165174800006015286753391927350),(1820,779215653327781921),(1469,386151938091902291317467345108046265342542131232948240)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 206858383340541685 267199366596461705 110696152942053214 117446819210139382) (.w4 254807320868620994 176980962980858090 122515434908226150 37230204755053030)) (.seq (.w4 60870580814152858 180927123041617866 168120093153232078 115197033840054898) (.w4 4158522789009682 164877921165049862 216952127561862838 28500923182193778))) (.seq (.seq (.w4 128989419320187434 86484425878079542 227224521215774198 173323274397750170) (.w4 177405009569321794 42291621742580646 70161037660461118 190210132435863106)) (.seq (.w4 300263433556399126 256217663619535530 132509390014321238 89164090222910538) (.w4 216950791973966510 54255548498152858 129838787772228002 110695594549516414)))) (.seq (.seq (.seq (.w4 115197085379400614 267056047834596386 297591139327085662 3031377357245550) (.w4 166145735621541890 309979358485353070 80298513268413018 168397539533592850)) (.seq (.w4 218393136526462562 297739186837325977 86484425874540726 176559141265542634) (.w4 113087629381800850 168401615457553818 176982805569803178 70165787824294122))) (.seq (.seq (.w4 111965753747511570 70461254472990 166145735462560086 309979358485353070) (.w4 111397765898901526 127016311424846059 218356663673752898 165442318731777358)) (.seq (.w4 5284547192099430 221740994664662986 164875258246135926 190210132320125230) (.seq (.w4 300263433556399126 166004937880571490 216956298119027826 118685037953225306) (.w4 68753696963892818 127585467538016962 221739732060282278 3026017064781770)))))) (.seq (.seq (.seq (.seq (.w4 297589421275022914 225817253863163058 165160474303992490 166004924993180250) (.w4 173318541303026290 43107748262909974 282252518502106478 178666660244953382)) (.seq (.w4 126315784913879782 57494118266902146 12174151483067746 63552367042043254) (.w4 32441311780733394 56365456441541194 297589962440769542 127723044090873010))) (.seq (.seq (.w4 176982522064080118 165582703938048598 166145671071863398 216952132135620278) (.w4 127620608955321486 165437877532426805 98453502085796450 250305559497870694)) (.seq (.w4 132509402775363414 249993578352017994 128989853117516526 176986005381776102) (.w4 298548011927802470 129026223062583926 182615083848633729 272826942037230398)))) (.seq (.seq (.seq (.w4 112662977331137714 177123508706546346 10629088550785638 111819673469391682) (.w4 20619534808029859 132509402650843166 234118484977288559 98453503140236834)) (.seq (.w4 48910153523596810 226523616791042722 165582695373406598 127585424671183474) (.w4 2885477152394330 132509402622270890 43277767672664998 278030710589194618))) (.seq (.seq (.w4 124486077375781826 239890843708493142 225818593768054934 307866479244804430) (.w4 176136705502419342 176985545721056346 37231772307489998 12180413596238182)) (.seq (.w4 168396448683201134 121534734785353831 293229462817152462 28224925476526602) (.seq (.w4 192465428179910690 15977370795838822 89163905732511962 177404983674999474) (.w4 10630750734324322 11758471714247486 2894578418128962 63548020585338902))))))) (.seq (.seq (.seq (.seq (.seq (.w4 60875988144038446 127581928529792410 132509402622270890 219797272815014822) (.w4 176135399830914737 27099604090196886 130817335937794819 212307897970400194)) (.seq (.w4 176981379605532014 88879767762571878 60875988419414970 219734043531873690) (.w4 20625680682780090 12177188033206294 165718777186812238 278556249171365558))) (.seq (.seq (.w4 14849456655369022 250020163217591942 95214152899567054 120970350364269514) (.w4 278456278395719294 36241189643297110 230177736310718838 60871676083905070)) (.seq (.w4 177123508698289038 10630750734324330 127582272124687166 267190480283700314) (.w4 218500351747359078 216946926635261126 307902484015026774 199358580242714093)))) (.seq (.seq (.seq (.w4 122517371724038598 309982227488378410 130961277507541014 132509407070327398) (.w4 125475328631276987 269303144808122758 126734935167011882 115195285909079482)) (.seq (.w4 20619362915260446 307585777267704218 297597611899030894 56367341992086350) (.w4 176419821265035822 10630742155006890 127585424583234370 12604159214160986))) (.seq (.seq (.w4 259174752907891302 165162063279759978 125441682934796890 298154755174897078) (.w4 210335313913777802 128713536534157242 96055322321295250 89019251246696526)) (.seq (.w4 56648576467011754 61011567422539334 84092489771453490 23715016377699970) (.seq (.w4 177262652718779758 10630742153958298 111256878143049114 12604159214158170) (.w4 259174752907891302 165162063279759978 31599000085533274 287741674493289006)))))) (.seq (.seq (.seq (.seq (.w4 176981190618448546 56367303387452006 123465667344802058 24559424121806834) (.w4 63544833780157818 307867239636600386 225817039037207438 267190480375975466)) (.seq (.w4 176981435472871782 20760499899900463 70375466279462 168120325084217434) (.w4 173464024761439146 12177188033206294 165718777186812238 105175484653047478))) (.seq (.seq (.w4 259312355016777634 28221523798334614 118858072486386094 194572990003880114) (.w4 226524720785328622 95775084402252998 59604265579645498 3031755149607378)) (.seq (.w4 93520063159797314 297592423541048930 118013518898988210 307866891578314018) (.seq (.w4 12174151375199658 176982522048872806 165723445721371222 132509415650038378) (.w4 173464243938856038 2927194272503830 28507809027130817 56791384112044586))))) (.seq (.seq (.seq (.w4 123787707118586622 86484425910323254 126034215530073522 52994332589103050) (.w4 89157201020780630 168401568169271682 176982779799868078 177405009452536722)) (.seq (.w4 166004924993049174 173327676698464882 225817039037207362 14115473371762218) (.w4 164880871979160930 192639494664557142 285069772020715025 267194049451989962))) (.seq (.seq (.w4 192602665398510070 221733633070009658 7953005979697570 13159451516404302) (.w4 774071218667634 3448169396502534 244812953338839146 124060639585182158)) (.seq (.w4 177123530019248074 165723437131305550 10629724237140586 122518604466950974) (.seq (.w4 294458099250829586 234686919501352114 166145670951797954 36984068773973686) (.w4 1308916387057 0 0 0))))))))
def a24 : List (Nat × Nat) := [(1604,95119098306614),(906,100067169067062),(916,70730462405631365784789127),(428,1010214387091559690547596681240),(192,11363757365883321098245),(862,337597496681274753297307944183091276750876),(1368,490055795765439834455034196197259465793541),(20,6383181497030213550097),(262,294682874667087),(304,495230422689021356412254789648)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 273247719966180545 62141865426752250 112662977451335974 7814669382652498) (.w4 166004938003644418 7116324922787598 113652142573420566 297731889712275638)) (.seq (.w4 96477277058437802 165721968255508626 176986851395703402 235668520485622706) (.w4 23717855453453386 221451423645371518 122515434781086526 89164090256461354))) (.seq (.seq (.w4 71358890840754 168115991568523606 116887550147762198 176981435472880234) (.w4 116040058512382103 221451234667990258 293370861473300914 127582271994924254)) (.seq (.w4 70530015759594 56367221814403414 211233140580618 111816258921890994) (.w4 114358200908585486 165864187459867306 132509411365298794 117698887770903358)))) (.seq (.seq (.seq (.w4 116044649971389578 63546714771362386 25966283774559810 113652142573420566) (.w4 117169089500750006 309978361968792166 308852014181356454 117165249693681122)) (.seq (.w4 309978361968792166 86774088152585126 94225709195398362 25966434070110622) (.w4 28224925208220522 95773151463670226 45954202576684610 176277099596683286))) (.seq (.seq (.w4 64954089809314094 294639071053678150 165721968255241394 176986851395703402) (.w4 85781395550674687 234683157264141562 294642236243773238 117449327534476466)) (.seq (.w4 13301013531398834 70809017712646 168115991568523606 2888668456358514) (.seq (.w4 225818701141844586 64989579161834306 38216342257863953 11478259303124190) (.w4 165441962011984090 116039916876795138 12073640671253094 116609163298546121)))))) (.seq (.seq (.seq (.seq (.w4 185281725941484818 116038426548311214 165301752896620250 70607206552158) (.w4 105626197437129046 293233792137889346 56648825642226498 177404674563318014)) (.seq (.w4 117169093845784598 309978361968792166 85818422373585830 26954787474702789) (.w4 115899321075964394 122514601499493322 117452325415882282 5282790603557350))) (.seq (.seq (.w4 166004998133186562 42291621697099934 165864187353435394 10630712089846378) (.w4 234540327867323198 132509415697486658 66361396057901447 111254026182395718)) (.seq (.w4 300263433558494618 309979379875908866 166147225852122022 233379940569649774) (.w4 166004929288405738 26112440185229938 116039899651048098 10626722008335082)))) (.seq (.seq (.seq (.w4 70529910772542 166004937880576342 117173040816654018 309978361968792166) (.w4 116566622722528166 110691875156984482 300263433658892590 60874029782340266)) (.seq (.w4 165721968375825986 176986851395703402 32126719475914774 12460763142882678) (.w4 110975046722191502 113087625076609622 5284547196685866 71504793239962))) (.seq (.seq (.w4 166004937880576342 42291621697099934 309979379875908866 10629724236092326) (.w4 117835849983005502 117729767588436630 110974952013759214 26115885850758074)) (.seq (.w4 117450848121325382 13301013531394850 168120093153231258 635936589025902) (.seq (.w4 173460936743781566 211233140576882 164879029336343730 116326154979180846) (.w4 132509402899224850 111010587330810790 110975050774675797 116883345281057510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 293227860511492486 64957586030926346 127583826906518882 168395989177666794) (.w4 14425831204259394 168120093153232078 221732318932832882 117165249693679734)) (.seq (.w4 309979379875905618 10629724236092326 277429013566919486 115196745994805458) (.w4 217231334838568526 13864899861750030 86484425949649402 16959303394466086))) (.seq (.seq (.w4 43277183550950510 89157201020780954 168401568169271682 117167508955665070) (.w4 176560588809633874 177123513000858534 165723445721240498 132509415650038378)) (.seq (.w4 225817039037211242 28500940196253226 45389500108315178 254808781157499334) (.w4 117589605369322258 226242425321095570 173323270092427854 17947923267261250)))) (.seq (.seq (.seq (.w4 89157287130238186 43277218060112562 166145735621541890 52989148289372782) (.w4 165721968138059782 176986851395703402 174872339041064982 117869306790091414)) (.seq (.w4 117165249693680082 309978361968792166 28224487149736870 24560003843261219) (.w4 13757637249274454 92824514692453373 173323265797459166 71504767942742))) (.seq (.seq (.w4 165864187459871062 216951968803005034 37264293908386418 57499139095988245) (.w4 15977246233927214 54398606433387410 254808819728712510 122515391704533230)) (.seq (.w4 168256806340202026 69033677283984282 42291621697099934 76636851671601742) (.seq (.w4 76775802470206570 113083119778989634 70808991108366 168115991568523606) (.w4 116324600194340886 132509402820837458 116849643850244714 254808781074006470)))))) (.seq (.seq (.seq (.seq (.w4 117588514530329250 70809004867974 168401568146590182 168114505509049006) (.w4 166004929288410022 216956298088616562 2889012109446554 56508509141110019)) (.seq (.w4 113654509340528266 240316578063518898 177263996923091350 165301220382413734) (.w4 166145671071863398 35539954867441334 111260454781425686 169808840213073054))) (.seq (.seq (.w4 212303246456458554 165160822147059182 166004929288409690 230464257883836086) (.w4 89019564607734278 65093495746136614 221875792234350154 254807625754020550)) (.seq (.w4 114775160641621118 78783210238574674 78747759525038565 127582272165190730) (.w4 52006158111575166 31597715981277970 292108811180508014 60875631862029510)))) (.seq (.seq (.seq (.w4 46802956601984482 212826369754318 300264722320916482 165160843662922638) (.w4 166004929288409690 122521443402191474 216947922795957438 77900396862539059)) (.seq (.w4 74810666201719026 56507830386755754 84092511217590334 120969985213007510) (.w4 111253368955411882 176279092366611114 119138022778669466 132509407059840530))) (.seq (.seq (.w4 243829301790217126 52707527285086494 774066935629154 3729644420136962) (.w4 227229967339421782 45395049260060178 130956978113551798 230460040259636678)) (.seq (.w4 165160474304123814 165864187504955994 173462998264386158 18229007406668050) (.seq (.w4 216946926455686130 11755283720146046 3033597889813930 300264176582987078) (.w4 168114432507973074 165864187504694182 216950882166182510 3263))))))))
def a25 : List (Nat × Nat) := [(2194,5152160407387086303181961634996240),(186,160185844231685457211269125),(20,779196960086695990),(97,89466709302489007018811397),(832,779196956932489232),(1637,5050775608558462384370892019195921),(900,2776720478204426079285973608564040967378894865),(815,3509272850090613010629161363357713)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 117164047312948413 287738153684077759 253681262149836202 297589421327319126) (.w4 124063706020258134 114772171247911614 165723437142315690 132509415650038378)) (.seq (.w4 117164047312951318 114355602621893823 123505381839408598 120126470998265298) (.seq (.w4 226517419262288394 267193516825182242 227228584403992650 253679728694068930) (.w4 56365456441541878 42300696959188998 176982522109305174 165723445721371222)))) (.seq (.seq (.w4 132509415650038378 122517277449194598 35536772126808338 114778042448547074) (.seq (.w4 46943470925159467 14707069680944302 166142299380842906 78463033376802347) (.w4 79308214050165830 125471338558719802 230459361663977042 80433336520345298))) (.seq (.w4 267193757445068350 111253368955797838 127582272127439770 124061790471520774) (.seq (.w4 225813388222071794 253684380286522178 12636590624674410 119141196717562261) (.w4 14713834441348054 351966139711650 3448169396502542 130675142549110870))))) (.seq (.seq (.seq (.w4 114779163547862570 2888694088532978 165301220371010470 132509407059841630) (.w4 216952132008345902 94610865786263826 129979396384950930 42998934368622114)) (.seq (.w4 111253360517385342 190206795135523102 164879372989039106 173464007580914262) (.seq (.w4 168395125711902846 70808981148334 166004937880576342 127582272079858074) (.w4 42291621705619750 117031676226508446 176977479769072234 216951895729051922)))) (.seq (.seq (.w4 283102486934163126 52567846452797178 301111367747307706 101966674912412770) (.seq (.w4 99010547540233846 272125019858078906 276204461318277174 13303654848596070) (.w4 214930950261146 42292137370388966 277045527702868658 127578621430664446))) (.seq (.w4 176560588809640210 177123513000858534 166145671071732658 173464243938856630) (.seq (.w4 225852223312566294 239184025052316041 235666129016787986 111537957864672886) (.w4 176279092449314870 173318541333828182 14434047409853250 166004938003644418)))))) (.seq (.seq (.seq (.seq (.w4 113646812484797922 40606689008230058 301815368560478310 203722649192698546) (.w4 165725013395706538 111397173204291254 23017625252826271 53699991355330062)) (.seq (.w4 274936200495439610 295204073784804626 111397190300274294 173464243804377686) (.seq (.w4 14434047409851514 300263433598075466 212723333010030 303363171672327346) (.w4 75647639208792690 101969724276416898 216955164347270726 125335162410570410)))) (.seq (.seq (.w4 177123538720592806 132509402715854494 81557750422347435 18509936868660510) (.seq (.w4 125329042182573506 165301220381889422 277051205601922150 56367505144873046) (.w4 217233714318745866 300263433593883850 216951968743495326 132509402765136498))) (.seq (.w4 96900249730188495 17099980760223030 309977889408228246 297591139327090370) (.seq (.w4 113086534202889886 70198223362003558 46092732224964037 277048637223798106) (.w4 42291621742580646 132509402715854494 231587506712451094 294502138670683262))))) (.seq (.seq (.seq (.w4 213741463998022 177405009453321354 225817038989365854 300263433572782766) (.seq (.w4 105628551079334570 111259201787201090 216954425471998870 126602830550081218) (.w4 176981435472874638 50314466031075915 130115731544933706 184584953599170098))) (.seq (.w4 293088725151845110 177267682278187142 165864178926031786 44687891483266150) (.seq (.w4 168120093153232310 100277279526425202 264660263619595194 20621905598680426) (.w4 168395503792758934 112520143894022394 220612955975648934 118996941740378682)))) (.seq (.seq (.w4 309977889599324510 297591139318439618 70161604549482142 176981435472874638) (.seq (.w4 130253462448541199 113086615759557542 62841492970641682 126596276385813574) (.w4 293508661205737490 57493100196464890 123923045837112998 248616189929783646))) (.seq (.w4 176141043594101222 111680610981188502 277051205601922458 60871190811054766) (.seq (.w4 129975032695163718 220608154250056614 203726596155181626 216950882165787790) (.w4 99011475410423479 29491695899282175 130254016535921938 3924646103806)))))))
def a26 : List (Nat × Nat) := [(394,3407744429058905593477681807237125),(1604,11610939446),(498,1121491424031670336),(941,779196960086687791),(703,1064705511698550842303494283310),(913,6526861085579447372682773271874041481381273734664217826709822289138799852148018831406)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 56 then (if page < 28 then (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x28145024a041407280c5014a02140328045004a0013ff27fc4ff49fe13fb27f44fe49fc13f727ec4fd49fa13f327e44fc49f813ef27dc4fb49f613eb27d44fa49f413e727cc4f948501019202e40507f48f6116262a1c5360a6a14c825c438d07070d8c145c2858478089611081e483690120022400b0014 else (if page < 2 then 0x28945124a241447288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142f285c50b4a16142b285450a4a141427284c5094a12142328445084a10141f283c5074a0e141b28345064a0c1417282c5054a0a141328245044a08140f281c5034a06140b else 0x29145224a441487290c5214a42148329045204a40147f28fc51f4a3e147b28f451e4a3c147728ec51d4a3a147328e451c4a38146f28dc51b4a36146b28d451a4a34146728cc5194a32146328c45184a30145f28bc5174a2e145b28b45164a2c145728ac5154a2a145328a45144a28144f289c5134a26144b)) else (if page < 5 then (if page < 4 then 0x29945324a6414c7298c5314a6214c329845304a6014bf297c52f4a5e14bb297452e4a5c14b7296c52d4a5a14b3296452c4a5814af295c52b4a5614ab295452a4a5414a7294c5294a5214a329445284a50149f293c5274a4e149b29345264a4c1497292c5254a4a149329245244a48148f291c5234a46148b else 0x2a145424a8415072a0c5414a8215032a045404a8014ff29fc53f4a7e14fb29f453e4a7c14f729ec53d4a7a14f329e453c4a7814ef29dc53b4a7614eb29d453a4a7414e729cc5394a7214e329c45384a7014df29bc5374a6e14db29b45364a6c14d729ac5354a6a14d329a45344a6814cf299c5334a6614cb) else (if page < 6 then 0x2a945524aa415472a8c5514aa215432a845504aa0153f2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a98152f2a5c54b4a96152b2a5454a4a9415272a4c5494a9215232a445484a90151f2a3c5474a8e151b2a345464a8c15172a2c5454a8a15132a245444a88150f2a1c5434a86150b else 0x2b145624ac415872b0c5614ac215832b045604ac0157f2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b))) else (if page < 10 then (if page < 8 then 0x2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b else (if page < 9 then 0x2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d02b9e5738ae695cc else 0x2c965928b2496482c8e5918b2296442c865908b2096402c7e58f8b1e963c2c7658e8b1c96382c6e58d8b1a96342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b0896102c1e5838b06960c)) else (if page < 12 then (if page < 11 then 0x2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd05998b3296642cc65988b3096602cbe5978b2e965c2cb65968b2c96582cae5958b2a96542ca65948b2896502c9e5938b26964c else 0x2d985b2cb6516c92d905b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb4916912d205a3cb47168d) else (if page < 13 then 0x2e185c2cb8517092e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b5cb6b16d52da85b4cb6916d12da05b3cb6716cd else 0x2e985d2cba517492e905d1cba317452e885d0cba117412e805cfcb9f173d2e785cecb9d17392e705cdcb9b17352e685cccb9917312e605cbcb97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x2f185e2cbc517892f105e1cbc317852f085e0cbc117812f005dfcbbf177d2ef85decbbd17792ef05ddcbbb17752ee85dccbb917712ee05dbcbb7176d2ed85dacbb517692ed05d9cbb317652ec85d8cbb117612ec05d7cbaf175d2eb85d6cbad17592eb05d5cbab17552ea85d4cba917512ea05d3cba7174d else (if page < 16 then 0x2f985f2cbe517c92f905f1cbe317c52f885f0cbe117c12f805efcbdf17bd2f785eecbdd17b92f705edcbdb17b52f685eccbd917b12f605ebcbd717ad2f585eacbd517a92f505e9cbd317a52f485e8cbd117a12f405e7cbcf179d2f385e6cbcd17992f305e5cbcb17952f285e4cbc917912f205e3cbc7178d else 0x3018602cc0518093010601cc0318053008600cc01180130005ffcbff17fd2ff85fecbfd17f92ff05fdcbfb17f52fe85fccbf917f12fe05fbcbf717ed2fd85facbf517e92fd05f9cbf317e52fc85f8cbf117e12fc05f7cbef17dd2fb85f6cbed17d92fb05f5cbeb17d52fa85f4cbe917d12fa05f3cbe717cd)) else (if page < 19 then (if page < 18 then 0x3098612cc2518493090611cc2318453088610cc211841308060fcc1f183d307860ecc1d1839307060dcc1b1835306860ccc191831306060bcc17182d305860acc1518293050609cc1318253048608cc1118213040607cc0f181d3038606cc0d18193030605cc0b18153028604cc0918113020603cc07180d else 0x3118622cc4518893110621cc4318853108620cc411881310061fcc3f187d30f861ecc3d187930f061dcc3b187530e861ccc39187130e061bcc37186d30d861acc35186930d0619cc33186530c8618cc31186130c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d) else (if page < 20 then 0x3198632cc6518c93190631cc6318c53188630cc6118c1318062fcc5f18bd317862ecc5d18b9317062dcc5b18b5316862ccc5918b1316062bcc5718ad315862acc5518a93150629cc5318a53148628cc5118a13140627cc4f189d3138626cc4d18993130625cc4b18953128624cc4918913120623cc47188d else 0x3218642cc8519093210641cc8319053208640cc811901320063fcc7f18fd31f863ecc7d18f931f063dcc7b18f531e863ccc7918f131e063bcc7718ed31d863acc7518e931d0639cc7318e531c8638cc7118e131c0637cc6f18dd31b8636cc6d18d931b0635cc6b18d531a8634cc6918d131a0633cc6718cd))) else (if page < 24 then (if page < 22 then 0x3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc991931326064bcc97192d325864acc9519293250649cc9319253248648cc9119213240647cc8f191d3238646cc8d19193230645cc8b19153228644cc8919113220643cc87190d else (if page < 23 then 0x3318662ccc519893310661ccc319853308660ccc11981330065fccbf197d32f865eccbd197932f065dccbb197532e865cccb9197132e065bccb7196d32d865accb5196932d0659ccb3196532c8658ccb1196132c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca9195132a0653cca7194d else 0x3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb19953328664ccc919913320663ccc7198d)) else (if page < 26 then (if page < 25 then 0x3418682cd051a093410681cd031a053408680cd011a01340067fccff19fd33f867eccfd19f933f067dccfb19f533e867cccf919f133e067bccf719ed33d867accf519e933d0679ccf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d533a8674cce919d133a0673cce719cd else 0x349a6930d259a4a34926920d239a46348a6910d219a4234826900d1f9a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a3430685cd0b1a153428684cd091a113420683cd071a0d) else (if page < 27 then 0x351a6a30d459a8a35126a20d439a86350a6a10d419a8235026a00d3f9a7e34fa69f0d3d9a7a34f269e0d3b9a7634ea69d0d399a7234e269c0d379a6e34da69b0d359a6a34d269a0d339a6634ca6990d319a6234c26980d2f9a5e34ba6970d2d9a5a34b26960d2b9a5634aa6950d299a5234a26940d279a4e else 0x359a6b30d659aca35926b20d639ac6358a6b10d619ac235826b00d5f9abe357a6af0d5d9aba35726ae0d5b9ab6356a6ad0d599ab235626ac0d579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d519aa235426a80d4f9a9e353a6a70d4d9a9a35326a60d4b9a96352a6a50d499a9235226a40d479a8e))))) else (if page < 42 then (if page < 35 then (if page < 31 then (if page < 29 then 0x361a6c30d859b0a36126c20d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f9ade35ba6b70d6d9ada35b26b60d6b9ad635aa6b50d699ad235a26b40d679ace else (if page < 30 then 0x369a6d30da59b4a36926d20da39b46368a6d10da19b4236826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d959b2a36526ca0d939b26364a6c90d919b2236426c80d8f9b1e363a6c70d8d9b1a36326c60d8b9b16362a6c50d899b1236226c40d879b0e else 0x371a6e30dc59b8a37126e20dc39b86370a6e10dc19b8237026e00dbf9b7e36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7236e26dc0db79b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e)) else (if page < 33 then (if page < 32 then 0x379c6f34de61bcb37946f24de41bc7378c6f14de21bc337846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373a6e70dcd9b9a37326e60dcb9b96372a6e50dc99b9237226e40dc79b8e else 0x381c7034e061c0b38147024e041c07380c7014e021c0338047004e001bff37fc6ff4dfe1bfb37f46fe4dfc1bf737ec6fd4dfa1bf337e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf) else (if page < 34 then 0x389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383c7074e0e1c1b38347064e0c1c17382c7054e0a1c1338247044e081c0f else 0x391c7234e461c8b39147224e441c87390c7214e421c8339047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7738ec71d4e3a1c7338e471c4e381c6f38dc71b4e361c6b38d471a4e341c6738cc7194e321c6338c47184e301c5f38bc7174e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f))) else (if page < 38 then (if page < 36 then 0x399c7334e661ccb39947324e641cc7398c7314e621cc339847304e601cbf397c72f4e5e1cbb397472e4e5c1cb7396c72d4e5a1cb3396472c4e581caf395c72b4e561cab395472a4e541ca7394c7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7254e4a1c9339247244e481c8f else (if page < 37 then 0x3a1c7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf else 0x3a9c7534ea61d4b3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f)) else (if page < 40 then (if page < 39 then 0x3b1c7634ec61d8b3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f else 0x3b9e7738ee69dcc3b967728ee49dc83b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7476e4edc1db73b6c76d4eda1db33b6476c4ed81daf3b5c76b4ed61dab3b5476a4ed41da73b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f) else (if page < 41 then 0x3c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c0077fceff1dfd3bf877ecefd1df93bf077dcefb1df53be877ccef91df13be077bcef71ded3bd877acef51de93bd0779cef31de53bc8778cef11de13bc0777ceef1ddd3bb8776ceed1dd93bb07758eea9dd43ba67748ee89dd0 else 0x3ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e12)))) else (if page < 49 then (if page < 45 then (if page < 43 then 0x3d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e823d027a00f3f9e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f399e723ce279c0f379e6e3cda79b0f359e6a3cd279a0f339e663cca7990f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e52 else (if page < 44 then 0x3da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e93 else 0x3e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed3)) else (if page < 47 then (if page < 46 then 0x3ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f13 else 0x3f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f53) else (if page < 48 then 0x3fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f93 else 0x40248045008200f401c8035006200b401480250042007400c80150022003400480050001fff3ffc7ff4ffe1ffb3ff47fe4ffc1ff73fec7fd4ffa1ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd3))) else (if page < 52 then (if page < 50 then 0x40a48145028204f409c8135026204b409481250242047408c8115022204340848105020203f407c80f501e203b407480e501c2037406c80d501a2033406480c5018202f405c80b5016202b405480a50142027404c8095012202340448085010201f403c807500e201b4034806500c2017402c805500a2013 else (if page < 51 then 0x41248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c205740ac815502a2053 else 0x41a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097412c825504a2093)) else (if page < 54 then (if page < 53 then 0x42248445088210f421c8435086210b421484250842107420c841508221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d741ac835506a20d3 else 0x42a485450a8214f429c85350a6214b429485250a42147428c85150a22143428485050a0213f427c84f509e213b427484e509c2137426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c8495092212342448485090211f423c847508e211b4234846508c2117422c845508a2113) else (if page < 55 then 0x432486450c8218f431c86350c6218b431486250c42187430c86150c22183430486050c0217f42fc85f50be217b42f485e50bc217742ec85d50ba217342e485c50b8216f42dc85b50b6216b42d485a50b4216742cc85950b2216342c485850b0215f42bc85750ae215b42b485650ac215742ac85550aa2153 else 0x43a687490e8a1d0439e87390e6a1cc439687290e4a1c8438e87190e2a1c4438687090e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434c86950d221a3434486850d0219f433c86750ce219b433486650cc2197432c86550ca2193)))))) else (if page < 84 then (if page < 70 then (if page < 63 then (if page < 59 then (if page < 57 then 0x4428884d10922114420883d107220d4418882d10522094410881d10322054408880d1012201440087fd0ff21fd43f887ed0fd21f943f087dd0fb21f543e687c90f8a1f043de87b90f6a1ec43d687a90f4a1e843ce87990f2a1e443c687890f0a1e043be87790eea1dc43b687690eca1d843ae87590eaa1d4 else (if page < 58 then 0x44a8894d129225144a0893d127224d4498892d12522494490891d12322454488890d1212241448088fd11f223d447888ed11d2239447088dd11b2235446888cd1192231446088bd117222d445888ad11522294450889d11322254448888d11122214440887d10f221d4438886d10d22194430885d10b2215 else 0x45288a4d149229145208a3d147228d45188a2d145228945108a1d143228545088a0d1412281450089fd13f227d44f889ed13d227944f089dd13b227544e889cd139227144e089bd137226d44d889ad135226944d0899d133226544c8898d131226144c0897d12f225d44b8896d12d225944b0895d12b2255)) else (if page < 61 then (if page < 60 then 0x45a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b145608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7d14f229d45388a6d14d229945308a5d14b2295 else 0x46288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f145e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d5) else (if page < 62 then 0x46a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19b233546688ccd199233146608cbd197232d46588cad195232946508c9d193232546488c8d191232146408c7d18f231d46388c6d18d231946308c5d18b2315 else 0x47288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb237546e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab2355))) else (if page < 66 then (if page < 64 then 0x47a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b547688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb2395 else (if page < 65 then 0x4828904d20924114820903d207240d4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f547e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d5 else 0x48a8914d229245148a0913d227244d4898912d22524494890911d22324454888910d2212441488090fd21f243d487890ed21d2439487090dd21b2435486890cd2192431486090bd217242d485890ad21524294850909d21324254848908d21124214840907d20f241d4838906d20d24194830905d20b2415)) else (if page < 68 then (if page < 67 then 0x492e925924aa49449269249248a490491e9239246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e123ba47648ea91d1239a47248e291c1237a46e48da91b1235a46a48d291a1233a46648ca9191231a46248c2918122fa45e48ba917122d245948b0915d22b2455 else 0x49ae935926aa4d449a69349268a4d0499e9339266a4cc49969329264a4c8498e9319262a4c449869309260a4c0497e92f925ea4bc497692e925ca4b8496e92d925aa4b4496692c9258a4b0495e92b9256a4ac495692a9254a4a8494e9299252a4a449469289250a4a0493e927924ea49c4936926924ca498) else (if page < 69 then 0x4a2e945928aa5144a269449288a5104a1e9439286a50c4a169429284a5084a0e9419282a5044a069409280a50049fe93f927ea4fc49f693e927ca4f849ee93d927aa4f449e693c9278a4f049de93b9276a4ec49d693a9274a4e849ce9399272a4e449c69389270a4e049be937926ea4dc49b6936926ca4d8 else 0x4ab695692aca5584aae95592aaa5544aa695492a8a5504a9e95392a6a54c4a9695292a4a5484a8e95192a2a5444a8695092a0a5404a7e94f929ea53c4a7694e929ca5384a6e94d929aa5344a6694bd297252d4a5894ad294a5284a4e9499292a5244a469489290a5204a3e947928ea51c4a36946928ca518)))) else (if page < 77 then (if page < 73 then (if page < 71 then 0x4b38966d2cd25994b30965d2cb25954b28964d2c925914b20963d2c7258d4b18962d2c525894b10961d2c2a5844b0696092c0a5804afe95f92bea57c4af695e92bca5784aee95d92baa5744ae695c92b8a5704ade95b92b6a56c4ad695a92b4a5684ace95992b2a5644ac695892b0a5604abe95792aea55c else (if page < 72 then 0x4bb8976d2ed25d94bb0975d2eb25d54ba8974d2e925d14ba0973d2e725cd4b98972d2e525c94b90971d2e325c54b88970d2e125c14b8096fd2df25bd4b7896ed2dd25b94b7096dd2db25b54b6896cd2d925b14b6096bd2d725ad4b5896ad2d525a94b50969d2d325a54b48968d2d125a14b40967d2cf259d else 0x4c38986d30d26194c30985d30b26154c28984d30926114c20983d307260d4c18982d30526094c10981d30326054c08980d30126014c0097fd2ff25fd4bf897ed2fd25f94bf097dd2fb25f54be897cd2f925f14be097bd2f725ed4bd897ad2f525e94bd0979d2f325e54bc8978d2f125e14bc0977d2ef25dd)) else (if page < 75 then (if page < 74 then 0x4cb8996d32d26594cb0995d32b26554ca8994d32926514ca0993d327264d4c98992d32526494c90991d32326454c88990d32126414c8098fd31f263d4c7898ed31d26394c7098dd31b26354c6898cd31926314c6098bd317262d4c5898ad31526294c50989d31326254c48988d31126214c40987d30f261d else 0x4d3a9a7134da69a4d329a6134ba6964d2a9a5134926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126814d0099fd33f267d4cf899ed33d26794cf099dd33b26754ce899cd33926714ce099bd337266d4cd899ad33526694cd0999d33326654cc8998d33126614cc0997d32f265d) else (if page < 76 then 0x4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826cf4d9c9b3536626cb4d949b2536426c74d8c9b1536226c34d849b0536026bf4d7c9af535e26bb4d749ae535c26b74d6c9ad535a26b34d649ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a95351a6a24d429a8134fa69e else 0x4e3c9c7538e271b4e349c6538c27174e2c9c5538a27134e249c45388270f4e1c9c35386270b4e149c2538427074e0c9c1538227034e049c0538026ff4dfc9bf537e26fb4df49be537c26f74dec9bd537a26f34de49bc537826ef4ddc9bb537626eb4dd49ba537426e74dcc9b9537226e34dc49b8537026df))) else (if page < 80 then (if page < 78 then 0x4ebc9d753ae275b4eb49d653ac27574eac9d553aa27534ea49d453a8274f4e9c9d353a6274b4e949d253a427474e8c9d153a227434e849d053a0273f4e7c9cf539e273b4e749ce539c27374e6c9cd539a27334e649cc5398272f4e5c9cb5396272b4e549ca539427274e4c9c9539227234e449c85390271f else (if page < 79 then 0x4f3c9e753ce279b4f349e653cc27974f2c9e553ca27934f249e453c8278f4f1c9e353c6278b4f149e253c427874f0c9e153c227834f049e053c0277f4efc9df53be277b4ef49de53bc27774eec9dd53ba27734ee49dc53b8276f4edc9db53b6276b4ed49da53b427674ecc9d953b227634ec49d853b0275f else 0x4fc09f7d3ef27dd4fb89f6d3ed27d94fb09f5d3eb27d54fa89f4d3e927d14fa09f3d3e727cc4f969f293e4a7c84f8e9f193e227c34f849f053e027bf4f7c9ef53de27bb4f749ee53dc27b74f6c9ed53da27b34f649ec53d827af4f5c9eb53d627ab4f549ea53d427a74f4c9e953d227a34f449e853d0279f)) else (if page < 82 then (if page < 81 then 0x5040a07d40f281d5038a06d40d28195030a05d40b28155028a04d40928115020a03d407280d5018a02d40528095010a01d40328055008a00d401280150009ffd3ff27fd4ff89fed3fd27f94ff09fdd3fb27f54fe89fcd3f927f14fe09fbd3f727ed4fd89fad3f527e94fd09f9d3f327e54fc89f8d3f127e1 else 0x50c0a17d42f285d50b8a16d42d285950b0a15d42b285550a8a14d429285150a0a13d427284d5098a12d42528495090a11d42328455088a10d42128415080a0fd41f283d5078a0ed41d28395070a0dd41b28355068a0cd41928315060a0bd417282d5058a0ad41528295050a09d41328255048a08d4112821) else (if page < 83 then 0x5140a27d44f289d5138a26d44d28995130a25d44b28955128a24d44928915120a23d447288d5118a22d44528895110a21d44328855108a20d44128815100a1fd43f287d50f8a1ed43d287950f0a1dd43b287550e8a1cd439287150e0a1bd437286d50d8a1ad435286950d0a19d433286550c8a18d4312861 else 0x51c0a37d46f28dd51b8a36d46d28d951b0a35d46b28d551a8a34d46928d151a0a33d46728cd5198a32d46528c95190a31d46328c55188a30d46128c15180a2fd45f28bd5178a2ed45d28b95170a2dd45b28b55168a2cd45928b15160a2bd45728ad5158a2ad45528a95150a29d45328a55148a28d45128a1))))) else (if page < 98 then (if page < 91 then (if page < 87 then (if page < 85 then 0x5244a485490291f523ca47148da91a5232a46148b29155228a44d48929115220a43d487290d5218a42d48529095210a41d48329055208a40d48129015200a3fd47f28fd51f8a3ed47d28f951f0a3dd47b28f551e8a3cd47928f151e0a3bd47728ed51d8a3ad47528e951d0a39d47328e551c8a38d47128e1 else (if page < 86 then 0x52e6a5c94b8a97052dea5b94b6a96c52d6a5a94b4a96852cea5994b2a96452c6a5894b0a96052bea5794aea95c52b6a5694aca95852aca5454a8294f529ca5354a6294b5292a5214a3a9455286a5054a0293e527aa4f149da93a5272a4c5498292f525ca4b5496292b5254a4a54942927524ca4954922923 else 0x5366a6c94d8a9b0535ea6b94d6a9ac5356a6a94d4a9a8534ea6994d2a9a45346a6894d0a9a0533ea6794cea99c5336a6694cca998532ea6594caa9945326a6494c8a990531ea6394c6a98c5316a6294c4a988530ea6194c2a9845306a6094c0a98052fea5f94bea97c52f6a5e94bca97852eea5d94baa974)) else (if page < 89 then (if page < 88 then 0x53e6a7c94f8a9f053dea7b94f6a9ec53d6a7a94f4a9e853cea7994f2a9e453c6a7894f0a9e053bea7794eea9dc53b6a7694eca9d853aea7594eaa9d453a6a7494e8a9d0539ea7394e6a9cc5396a7294e4a9c8538ea7194e2a9c45386a7094e0a9c0537ea6f94dea9bc5376a6e94dca9b8536ea6d94daa9b4 else 0x5466a8c9518aa30545ea8b9516aa2c5456a8a9514aa28544ea899512aa245446a889510aa20543ea87950eaa1c5436a86950caa18542ea85950aaa145426a849508aa10541ea839506aa0c5416a829504aa08540ea819502aa045406a809500aa0053fea7f94fea9fc53f6a7e94fca9f853eea7d94faa9f4) else (if page < 90 then 0x54e6a9c9538aa7054dea9b9536aa6c54d6a9a9534aa6854cea999532aa6454c6a989530aa6054bea97952eaa5c54b6a96952caa5854aea95952aaa5454a6a949528aa50549ea939526aa4c5496a929524aa48548ea919522aa445486a909520aa40547ea8f951eaa3c5476a8e951caa38546ea8d951aaa34 else 0x5566aac9558aab0555eaab9556aaac5556aaa9554aaa8554eaa99552aaa45546aa89550aaa0553eaa7954eaa9c5536aa6954caa98552eaa5954aaa945526aa49548aa90551eaa39546aa8c5516aa29544aa88550eaa19542aa845506aa09540aa8054fea9f953eaa7c54f6a9e953caa7854eea9d953aaa74))) else (if page < 94 then (if page < 92 then 0x55f0abdd57aaaf455e6abc9578aaf055deabb95762aeb55d4aba55742ae755caab91571aae255c2ab8156faade55baab7156daada55b2ab6156baad655aaab51569aad255a2ab41567aace559aab2d5652ac8558eab19562aac45586ab09560aac0557eaaf955eaabc5576aae955caab8556eaad955aaab4 else (if page < 93 then 0x5676ace959cab37566cacd559a2b335664acc55982b2f565aacb1595ab2a5652aca1593ab26564aac91591ab225642ac8158fab1e563aac7158dab195630ac5d58b2b155628ac4d5892b115620ac3d5872b0d5618ac2d5852b095610ac1d5832b055608ac0d5812b015600abfd57f2afd55f8abed57d2af9 else 0x56fcadf55be2b7b56f4ade55bc2b7656eaadd15b9ab7256e2adc15b7ab6e56daadb15b5ab6a56d2ada15b3ab6656caad915b1ab6256c2ad815afab5e56baad715adab5a56b2ad615abab5656aaad515a9ab5256a2ad415a7ab4e569aad315a5ab4a5692ad215a3ab46568aad115a1ab425680acfd59f2b3d)) else (if page < 96 then (if page < 95 then 0x5782af015dfabbe577aaef15ddabba5772aee15dbabb6576aaed15d92bb15760aebd5d72bad5758aead5d52ba95750ae9d5d32ba55748ae8d5d12ba15740ae7d5cf2b9d5738ae6d5cd2b995730ae5d5cb2b955728ae4d5c92b915720ae3d5c72b8d5716ae295c42b87570cae155c22b835704ae055c02b7f else 0x5802b0015ffabfe57faaff15fdabfa57f2afe15fbabf657eaafd15f9abf257e2afc15f7abee57daafb15f5abea57d2afa15f3abe657caaf915f1abe257c2af815efabde57baaf715edabda57b2af615ebabd657aaaf515e9abd257a2af415e7abce579aaf315e5abca5792af215e3abc6578aaf115e1abc2) else (if page < 97 then 0x5882b10161fac3e587ab0f161dac3a5872b0e161bac36586ab0d1619ac325862b0c1617ac2e585ab0b1615ac2a5852b0a1613ac26584ab091611ac225842b08160fac1e583ab07160dac1a5832b06160bac16582ab051609ac125822b041607ac0e581ab031605ac0a5812b021603ac06580ab011601ac02 else 0x5902b20163fac7e58fab1f163dac7a58f2b1e163bac7658eab1d1639ac7258e2b1c1637ac6e58dab1b1635ac6a58d2b1a1633ac6658cab191631ac6258c2b18162fac5e58bab17162dac5a58b2b16162bac5658aab151629ac5258a2b141627ac4e589ab131625ac4a5892b121623ac46588ab111621ac42)))) else (if page < 105 then (if page < 101 then (if page < 99 then 0x5982b30165facbe597ab2f165dacba5972b2e165bacb6596ab2d1659acb25962b2c1657acae595ab2b1655acaa5952b2a1653aca6594ab291651aca25942b28164fac9e593ab27164dac9a5932b26164bac96592ab251649ac925922b241647ac8e591ab231645ac8a5912b221643ac86590ab211641ac82 else (if page < 100 then 0x5a02b40167facfe59fab3f167dacfa59f2b3e167bacf659eab3d1679acf259e2b3c1677acee59dab3b1675acea59d2b3a1673ace659cab391671ace259c2b38166facde59bab37166dacda59b2b36166bacd659aab351669acd259a2b341667acce599ab331665acca5992b321663acc6598ab311661acc2 else 0x5a82b50169fad3e5a7ab4f169dad3a5a72b4e169bad365a6ab4d1699ad325a62b4c1697ad2e5a5ab4b1695ad2a5a52b4a1693ad265a4ab491691ad225a42b48168fad1e5a3ab47168dad1a5a32b46168bad165a2ab451689ad125a22b441687ad0e5a1ab431685ad0a5a12b421683ad065a0ab411681ad02)) else (if page < 103 then (if page < 102 then 0x5b02b6016bfad7e5afab5f16bdad7a5af2b5e16bbad765aeab5d16b9ad725ae2b5c16b7ad6e5adab5b16b5ad6a5ad2b5a16b3ad665acab5916b1ad625ac2b5816afad5e5abab5716adad5a5ab2b5616abad565aaab5516a9ad525aa2b5416a7ad4e5a9ab5316a5ad4a5a92b5216a3ad465a8ab5116a1ad42 else 0x5b82b7016dfadbe5b7ab6f16ddadba5b72b6e16dbadb65b6ab6d16d9adb25b62b6c16d7adae5b5ab6b16d5adaa5b52b6a16d3ada65b4ab6916d1ada25b42b6816cfad9e5b3ab6716cdad9a5b32b6616cbad965b2ab6516c9ad925b22b6416c7ad8e5b1ab6316c5ad8a5b12b6216c3ad865b0ab6116c1ad82) else (if page < 104 then 0x5c06b809700ae005bfeb7f96feadfc5bf6b7e96fcadf85beeb7d96faadf45be6b7c96f8adf05bdeb7b96f6adec5bd6b7a56f42de75bccb7956f22de35bc4b7856f02ddf5bbcb7756ee2ddb5bb4b7656ec2dd75bacb7556ea2dd35ba4b7456e7adce5b9ab7316e5adca5b92b7216e3adc65b8ab7116e1adc2 else 0x5c88b90d7212e415c80b8fd71f2e3d5c78b8ed71d2e395c70b8dd71b2e355c68b8cd7192e315c60b8bd7172e2d5c58b8ad7152e295c50b89d7132e255c48b88d7112e215c40b87d70f2e1d5c38b86d70d2e195c30b85d70b2e155c28b84d7092e115c20b83d7072e0d5c16b829704ae085c0eb819702ae04))) else (if page < 108 then (if page < 106 then 0x5d0aba11741ae825d02ba0173fae7e5cfab9f173dae7a5cf2b9e173bae765ceab9d1739ae725ce2b9c1737ae6e5cdab9b1735ae6a5cd2b9a1733ae665ccab991731ae625cc2b98172fae5e5cbab97172dae5a5cb2b96172bae565caab951729ae525ca2b941727ae4e5c9ab931725ae4a5c92b91d7232e45 else (if page < 107 then 0x5d8cbb157622ec35d84bb057602ebf5d7cbaf575e2ebb5d74bae575c2eb75d6cbad575a2eb35d64bac57582eaf5d5cbab57562eab5d54baa57542ea75d4cba957522ea35d44ba857502e9f5d3cba7574e2e9b5d34ba6574c2e975d2cba5574a2e935d24ba457482e8f5d1cba357462e8b5d14ba257442e86 else 0x5e12bc21783af065e0abc11781af025e02bc0177faefe5dfabbed77caef85deebbd977aaef45de6bbc9778aef05ddebbb9776aeec5dd6bba57742ee75dccbb957722ee35dc4bb857702edf5dbcbb7576e2edb5db4bb6576c2ed75dacbb5576a2ed35da4bb457682ecf5d9cbb357662ecb5d94bb257642ec7)) else (if page < 110 then (if page < 109 then 0x5e94bd257a42f475e8cbd157a22f435e84bd057a02f3f5e7cbcf579e2f3b5e74bce579c2f375e6cbcd579a2f335e64bcc57982f2f5e5cbcb57962f2a5e52bca1793af265e4abc91791af225e42bc8178faf1e5e3abc7178daf1a5e32bc6178baf165e2abc51789af125e22bc41787af0e5e1abc31785af0a else 0x65d6c46d7c8af905f1cbe2d7c4af885f0ebe197c2af845f04be057bf2f7d5ef8bde97bc2f775eecbdd57ba2f735ee4bdc57b82f6f5edcbdb57b62f6b5ed4bda57b42f675eccbd957b22f635ec4bd857b02f5f5ebcbd757ae2f5b5eb4bd657ac2f575eacbd557aa2f535ea4bd457a82f4f5e9cbd357a62f4b) else (if page < 111 then 0x6aa2c3f5834b0496fc6d4edc2335506ff4d95db3e32e47070c33193bb7016c16d701c2037056232da9d963b32261ece1d9b15b2b06c2cdaf1b503778629addcda52b7597130dc6d8cf32166bfcc479b8737e16d80e1b1abbb03d6ca2d5e9b1bb53f6a70c3c1895375d6c0eda7dc4eb30d711ed8099213549 else 0x338f657acead8f836426310c17d85c38906208d55985f31aa6724c625b91b77163cccdf5b7733646b1acc8589cb8426b92c9c189332a260eed3e9aafb6036ce6dad9a6035ac6014c9e190030a06e4ec3a1b88306f6feac84d981b306)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<12286 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-12286)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 64, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg81 : ∀ i : Fin 64, wantedMask (5184+i.val)=outRhs (5184+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg82 : ∀ i : Fin 64, wantedMask (5248+i.val)=outRhs (5248+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg83 : ∀ i : Fin 64, wantedMask (5312+i.val)=outRhs (5312+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg84 : ∀ i : Fin 64, wantedMask (5376+i.val)=outRhs (5376+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg85 : ∀ i : Fin 64, wantedMask (5440+i.val)=outRhs (5440+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg86 : ∀ i : Fin 64, wantedMask (5504+i.val)=outRhs (5504+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg87 : ∀ i : Fin 64, wantedMask (5568+i.val)=outRhs (5568+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg88 : ∀ i : Fin 64, wantedMask (5632+i.val)=outRhs (5632+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg89 : ∀ i : Fin 64, wantedMask (5696+i.val)=outRhs (5696+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg90 : ∀ i : Fin 64, wantedMask (5760+i.val)=outRhs (5760+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg91 : ∀ i : Fin 64, wantedMask (5824+i.val)=outRhs (5824+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg92 : ∀ i : Fin 64, wantedMask (5888+i.val)=outRhs (5888+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg93 : ∀ i : Fin 64, wantedMask (5952+i.val)=outRhs (5952+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg94 : ∀ i : Fin 64, wantedMask (6016+i.val)=outRhs (6016+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg95 : ∀ i : Fin 64, wantedMask (6080+i.val)=outRhs (6080+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg96 : ∀ i : Fin 64, wantedMask (6144+i.val)=outRhs (6144+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg97 : ∀ i : Fin 64, wantedMask (6208+i.val)=outRhs (6208+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg98 : ∀ i : Fin 64, wantedMask (6272+i.val)=outRhs (6272+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg99 : ∀ i : Fin 64, wantedMask (6336+i.val)=outRhs (6336+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg100 : ∀ i : Fin 64, wantedMask (6400+i.val)=outRhs (6400+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg101 : ∀ i : Fin 64, wantedMask (6464+i.val)=outRhs (6464+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg102 : ∀ i : Fin 64, wantedMask (6528+i.val)=outRhs (6528+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg103 : ∀ i : Fin 64, wantedMask (6592+i.val)=outRhs (6592+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg104 : ∀ i : Fin 64, wantedMask (6656+i.val)=outRhs (6656+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg105 : ∀ i : Fin 64, wantedMask (6720+i.val)=outRhs (6720+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg106 : ∀ i : Fin 64, wantedMask (6784+i.val)=outRhs (6784+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg107 : ∀ i : Fin 64, wantedMask (6848+i.val)=outRhs (6848+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg108 : ∀ i : Fin 64, wantedMask (6912+i.val)=outRhs (6912+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg109 : ∀ i : Fin 64, wantedMask (6976+i.val)=outRhs (6976+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg110 : ∀ i : Fin 64, wantedMask (7040+i.val)=outRhs (7040+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg111 : ∀ i : Fin 49, wantedMask (7104+i.val)=outRhs (7104+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<7153) : wantedMask i=outRhs i := by
  by_cases he0_56 : i<3584
  · by_cases he0_28 : i<1792
    · by_cases he0_14 : i<896
      · by_cases he0_7 : i<448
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
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := outPg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := outPg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := outPg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := outPg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_10 : i<640
          · by_cases he7_8 : i<512
            · have h := outPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · by_cases he8_9 : i<576
              · have h := outPg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
              · have h := outPg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
          · by_cases he10_12 : i<768
            · by_cases he10_11 : i<704
              · have h := outPg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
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
      · by_cases he14_21 : i<1344
        · by_cases he14_17 : i<1088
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
          · by_cases he17_19 : i<1216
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
              · have h := outPg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
        · by_cases he21_24 : i<1536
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
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
    · by_cases he28_42 : i<2688
      · by_cases he28_35 : i<2240
        · by_cases he28_31 : i<1984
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
          · by_cases he31_33 : i<2112
            · by_cases he31_32 : i<2048
              · have h := outPg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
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
      · by_cases he42_49 : i<3136
        · by_cases he42_45 : i<2880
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
        · by_cases he49_52 : i<3328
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
              · have h := outPg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
  · by_cases he56_84 : i<5376
    · by_cases he56_70 : i<4480
      · by_cases he56_63 : i<4032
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
          · by_cases he59_61 : i<3904
            · by_cases he59_60 : i<3840
              · have h := outPg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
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
        · by_cases he63_66 : i<4224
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
              · have h := outPg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
      · by_cases he70_77 : i<4928
        · by_cases he70_73 : i<4672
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
              · have h := outPg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
        · by_cases he77_80 : i<5120
          · by_cases he77_78 : i<4992
            · have h := outPg77 ⟨i-4928,by omega⟩
              rw [show 4928+(i-4928)=i by omega] at h
              exact h
            · by_cases he78_79 : i<5056
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := outPg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := outPg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
    · by_cases he84_98 : i<6272
      · by_cases he84_91 : i<5824
        · by_cases he84_87 : i<5568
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
          · by_cases he87_89 : i<5696
            · by_cases he87_88 : i<5632
              · have h := outPg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
        · by_cases he91_94 : i<6016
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
          · by_cases he94_96 : i<6144
            · by_cases he94_95 : i<6080
              · have h := outPg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · have h := outPg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
            · by_cases he96_97 : i<6208
              · have h := outPg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
              · have h := outPg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
      · by_cases he98_105 : i<6720
        · by_cases he98_101 : i<6464
          · by_cases he98_99 : i<6336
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
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := outPg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := outPg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := outPg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := outPg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
        · by_cases he105_108 : i<6912
          · by_cases he105_106 : i<6784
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
          · by_cases he108_110 : i<7040
            · by_cases he108_109 : i<6976
              · have h := outPg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := outPg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
            · by_cases he110_111 : i<7104
              · have h := outPg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := outPg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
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
