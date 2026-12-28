import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4cc13204bc12e04b412c04a412604901230488110043410c042c10a0424108041810503fc0ee03a00e603700d903600d603540d003380cc032c0c402cc0b202c40af02b80a7026809502500930248091024008d022c08a021c08501e403f00ec02c00ac024006c01a00640180058014 else 0x83c20e083420c082c20a080c202080420007e41f807dc1f607d41f407bc1ee07b41ec07ac1ea079c1e207801d9074c1cd07301a706981a5068c199066018f063818b05dc17605bc16e05b016b0590150053414c0514144050c142050414004fc13e04f413b04e813904e013704d4134) else (if page < 3 then 0xb102c20b042c00af82b50ac82af0ab82ac0aa42a80a982a50a882a10a8029f0a742970a582950a502930a0828009c026f09b826d09a826909a0264098c262097825b095c253093824d0930247091024108f823c08ec23a08e423808dc23508c823108c022f088421c086c21a0860211 else 0xf583c20f003b80ed43b20ec43af0eb83ad0eb03ab0ea839d0e7039b0e683990e5038b0e283890e203870e183620d843600c4c3060c143040c0c3020c043000bf42fc0bec2fa0be42ea0ba42e20b842df0b742da0b5c2d50b502d30b482d10b402cf0b382cd0b302cb0b282c80b1c2c5)) else (if page < 6 then (if page < 5 then 0x13a04e713904de135c4c913084bf12f84bd12f04ba12e04b712d84b512c84a6126c496124c48e1230489122048311f847d11f047b11e847911e047611d047311a8444110843210c042f10ac420107c41e106c416103040b102840910203fc0fec3fa0fe43f80fdc3f60fd43f30fc83ef else 0x16b45ac16a85a81660590163858b160857f15f457c1588561158055e1574551154054e153454c1528546150053f14f853d14f053b14e853914e0537148c5221484520147c51e147451c146c51a14645181458515144c512144450e143050b142850914144fe13b84ed13b04eb13a84e9) else (if page < 7 then 0x197865d197065b1968659196065719546531948651193464c192c64a18e063518cc63218c463018bc62e18a8629189c625188c620184c60e183460118005ff17f85fd17f05fb17e45f817dc5f617d05f317c85ed17ac5e9178c5d717445d017385c817105c216ec5b516d05b316c85b1 else (if page < 8 then 0x1dd87741d8c75f1d747541d4074f1d3874c1d2c74a1d207461d0c7401cfc73e1cf07381cd072c1c4c7121c4470b1c287091bec6f21bc46f01bbc6ee1bb46cc1ad46b41acc6b21ac46a71a906a21a686991a546941a246881a186841a0c67519d066e19ac668199c664198c662198465f else 0x2068814203480920187fe1ff47fc1fec7fa1fe47f81fdc7f61fd47f41fcc7f21fc47ed1fb07eb1fa87e61f207c61f147c41f0c7be1ef47bc1eec7ba1ee47b71ecc7ab1e7c79e1e607961e507931e487911e3c78e1e3078b1e287891e207871e187851e107821e047801dfc77e1de0777)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x24b492c24ac92a246891624449102434907241090323e88f923e08f023a48e523908e323888e0236c8d923588d523488ce23308cb22ec8b622b08ab22a089a2260897223c88e223487421c887121508532120846211483720d483420ac82a20a4828209c8262094824208c821208081f else 0x28fca3d28f0a3b28e8a3928dca3528d0a3328c8a3128c0a2f28b8a2c289ca1b2858a0f2838a0728189f027bc9ee27b49eb278c9e227609d727509d0273c9ae26a89a926949a0267899d267099b2668996264c98825f497c25e897925b896c25a8965254c950253894d24f893d24bc92e) else (if page < 12 then 0x448d11644210fd43c10e443350c342e0a8f2a38a8d2a30a8b2a24a872a18a852a10a832a00a7f29f8a7d29f0a7929d8a7429cca7229c4a7029bca6e29b4a6c29aca6929a0a672998a64298ca622984a60297ca5e2970a5b2968a592960a532944a50293ca4e2934a4c292ca462914a40 else (if page < 13 then 0x4fa13e74f993e24f853df4f793dd4f713a84e9139c4e4d37d4dc936a4d8d35c4d493444cd932a4c8931e4c513064be12e74b592c64ad12a74a8d2984a3528549d126449612514905238487d21048211fc47b11dd473d1c346d51a54661193462117945ad15c453914d452513244bd12d else 0x513944b51294495121447511544450fd43750d143350c942f50b542c50a942950a142750994255091422508141f507141b5069418505d4165055414504d4125045410503d40e5035409501d406501540450054004ffd3fe4ff53fc4fed3fa4fe53f84fd93f54fd13f34fb13eb4fa93e9))) else (if page < 16 then (if page < 15 then 0x53594d353414cf53354cc53254c8531d4c253054c052fd4bd52e54b752d94b252b14a952954a4528d4a2528549e527149a52654985255492523d48b52214855209481520147f51f947851dd47551d147251c146d51ad46a51a146751994655191462518145f516d45a515d454514d450 else 0x555d5555551550553554b5529547551954154fd53e54e953854dd53454c952b54a9528549d5265495521547551b5469518545d515544d512544550f543950d543150a5425507540950153f94fc53ed4f953e14f553c14ef53b54ea53994e553914e353814de53754dc536d4da53654d8) else (if page < 17 then 0x57415cf57395cd57315cb57255c5570d5be56e55b856d55b356b95ad56b15ab56a95a856955a2568159f567559c5669599566159756595955651593564158f56395875619584560d58155f957d55f157a55e157755d957355b956b55a956955a1565558d562558155f557955b5569558 else (if page < 18 then 0x5959654594d652593d64e5925648591d646591564058f963d58ed63a58e563458c562f58b962b58a562658956235885620587961a5859615584960f583160b58296095819602580560057fd5fe57e15f757d95f457cd5f057bd5e757995e557855e0577d5dc57615d757595d557495d1 else 0x5b716da5b656d85b596d55b516d25b416cf5b396cd5b156c45b056bf5af96bd5af16ba5ae16b75ad96b55acd6b25ac56aa5a9d6a55a8969f5a7969c5a5d6965a4968e5a3568c5a256865a116825a0567b59e967959dd67459c966f59b166659916635989661597d65d596d65a5961657))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x5d997635d8975f5d7975c5d617565d557545d497515d3974c5d2d7485d1d7465d157445d097415cfd73c5ced73a5ce57325cc57305ca97285c9d7265c9571a5c597145c497115c3970c5c1d7045c0d7025c016ff5bf96fd5bed6f95bdd6f45bcd6f25bc16ef5bb96ed5b9d6e65b856df else 0x5fb57e95fa17e75f997e45f897e15f817df5f757db5f657d75f557d45f457cf5f357ca5f217c75f117c15efd7be5ef17b95ee17b35ebd7ad5ead7aa5e9d7a45e8579f5e7579b5e697995e5978c5e2d78a5e157835e0577f5df977c5ded77a5de57765dd57725db576c5dad7695da1767) else (if page < 22 then 0x620187e61f587c61ed87a61d987561d187061bd86e61b586b619d8656189856615584f613984a6121843610583f60f183b60e983960d983560cd82d60ad82a609d820607d81e6075818605d8166055814604d811603d80e601d806600d8015ff57fb5fe97f95fd97f45fcd7f25fc57ee else 0x640590063f58fb63e98f863dd8f663d18f363c98f163c18ef63b58ec63ad8e963a18e763998e563918e163718d963618d763598d5634d8d263218c762e98b962e18b762d98b562cd8b262c58af62b98ad62b18ab62a98a9629d8a662958a462898a1627989b626989462458906235883)) else (if page < 25 then (if page < 24 then 0x657595a65659586559954654d951653d94e653594c652d94a6525948651d9466515944650d942650594064fd93d64f193a64d593364c993164c192e64b592b64a5928649d9266495924648d922648191d646d9196455914644d9126445910643d90e643590c642d90864199056411903 else 0x67299c767199c567119c266fd9be66f59bb66e19b566cd9b266c59ae66b19aa66a19a766999a466899a1667999c666d99966619966655994664998f663598b661d98666159846609981660197f65f997c65ed97a65e597765d997265c597065bd96d65a996965a1965658d962658595f) else (if page < 26 then 0x68f9a3d68eda3968e1a3768c9a3068a9a2968a1a276895a246885a206879a1b685da166855a14684da126845a0d6831a0a6821a076819a056809a0168019ff67f19f967dd9f467cd9f267b99ec67ad9ea679d9e567919e067759db67699d8675d9d667519d267459d067399cd67319cb else (if page < 27 then 0x6ac1aad6ab1aab6aa9aa76a99aa46a8daa26a85a9e6a71a9b6a69a996a61a976a51a936a41a8f6a1da866a15a846a0da8069fda7d69eda7a69e5a7769d9a7269c1a6f69b5a6c699da646985a5f6979a5a6965a54694da52693da4e6935a496921a476919a456911a436909a416901a3f else 0x6c81b1c6c6db186c55b146c4db116c31b0b6c1db066c15b036c09b016c01afd6bf1afb6be9af96bd9af56bd1af26bbdaee6bb5aeb6ba9ae96ba1ae76b95ae46b8dae26b85ae06b71adb6b69ad76b49ad06b35acb6b29ac96b21ac66b15ac06af5abc6aedaba6ae1ab76ad5ab36ac9ab1)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x6e19b846e0db826e05b806df9b7d6de9b786dddb756dd1b736dc9b706dbdb6d6da9b696d9db666d95b646d8db616d7db5d6d6db5a6d65b586d59b546d4db516d41b4e6d31b4a6d21b466d0db426d01b3f6cf5b3b6ce5b366cd5b346ccdb316cc1b2f6cb9b2c6cadb256c91b236c89b21 else 0x701dc067005bff6ff5bfb6fe9bf86fddbf66fd5bf46fcdbea6fa5be66f89be06f7dbde6f75bdb6f61bd56f4dbd26f45bce6f31bca6f25bc76f19bc16f01bbf6ef5bbc6eedbba6eddbb66ecdbb26eb5ba86e99ba16e7db9e6e65b986e55b946e4db926e45b8e6e35b8c6e29b896e21b87) else (if page < 31 then 0x71c1c6f71adc6a719dc637189c617181c5f7175c5c716dc5a7159c557151c527145c507139c4c7129c497121c457111c437109c3e70f1c3b70e9c3970ddc3670d5c3470cdc2f70b9c2c70a9c2970a1c257091c227085c207075c1c706dc18705dc167051c137049c117039c0d7029c08 else (if page < 32 then 0x738dce27385cdd7371cd97361cd77359cd4734dcd27345ccf732dcca7325cc77309cbe72f5cbc72edcba72e5cb672d5cb472c9cb172c1caf72b1caa7299ca57289ca17271c9b7261c967255c94724dc927245c90723dc8e7235c8c7221c867215c847201c7d71f1c7971ddc7671d5c74 else 0x7565d58755dd567555d54752dd467515d447501d3e74e1d3674cdd3274b9d2d74b1d28749dd267495d237489d217481d1f7475d1b7465d187455d147449d10743dd0c7421d077419d027405cff73f9cfd73edcfa73e1cf773d9cf573cdcf273c5cf073bdcec73adcea739dce67395ce4))) else (if page < 35 then (if page < 34 then 0x76fddbd76eddba76e5db876dddb676d5db476c9db176bddae76b5dac76a9da976a1da7768dda27681d9f7679d9d7671d997659d957651d8f7639d8d7631d8b7629d877619d857611d8275f9d7c75e5d7875d1d7375c9d7175c1d6f75b9d6c759dd667595d64758dd627585d5f756dd5a else 0x78e1e3778d9e3578cde3178bde2e78b5e2c78ade2a78a5e28789de217881e1d7871e1b7865e17784de117839e0d7831e0b7819e057809e0077fddfe77f5df977dddf677cddf277c5def77b9ded77b1de77795de27785dde7775ddc7769dd9774ddd17741dcf772ddca7721dc67715dc1) else (if page < 36 then 0x7b05ebd7ae9eb87ad9eb57ad1eb37ac9eb07ab5eab7aa9ea97aa1ea77a99ea57a91ea37a85ea07a7de9e7a71e967a51e927a2de867a15e8479f5e7c79ede7479cde7279bde6c79a9e6979a1e667995e647989e5e7965e577951e537949e507935e4b7925e467915e447905e3e78f5e39 else (if page < 37 then 0x7ca5f287c99f237c89f217c79f1c7c6df1a7c65f187c5df157c51f137c49f0f7c35f0c7c2df0a7c25f087c19f057c11f037c09f007bfdefe7bf5efb7be5ef87bd9ef27bc5eef7bb9eed7bb1eeb7b99ee57b6deda7b65ed87b5ded67b55ed27b45ed07b39ecc7b2deca7b21ec77b11ec2 else 0x7f1dfaf7e1df817d81f5f7d79f5d7d71f5b7d69f597d61f577d59f557d51f537d49f517d41f4e7d35f4c7d25f477d19f457d11f437d09f417d01f3f7cf5f3c7cedf3a7ce5f387cddf357cc9f317cc1f2f7cb9f2d7cb1f2a))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2418 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 50, refAt (2368+i.val)<8136 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2418) : refAt i<8136 := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := inPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := inPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := inPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := inPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := inPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := inPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := inPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_28 : i<1792
    · by_cases he19_23 : i<1472
      · by_cases he19_21 : i<1344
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
          · have h := inPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := inPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := inPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases he25_26 : i<1664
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
    · by_cases he28_33 : i<2112
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := inPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := inPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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
      · by_cases he33_35 : i<2240
        · by_cases he33_34 : i<2176
          · have h := inPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3082, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2418) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 3082, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 339957770728056261 38774434363414226 320248174109328446 10636046590875718) (.w4 340278424387262978 268463478826275773 227367199958049302 181764903785796414)) (.seq (.w4 49892966573606782 250444059255834566 236088650738370882 292388946216953122) (.w4 339957770728053238 38211411390301490 218645461358674818 234257873953826234))) (.seq (.seq (.w4 176699647125431466 340238257662529018 50597878181727586 328386129038476698) (.w4 340239413125251866 339957770728053238 38211411390301490 218645461358674818)) (.seq (.w4 205557467963001794 330250878252548398 178393457550992823 337282989645436978) (.w4 49189210524161990 50035151593350582 50455933700081034 250443891731007866)))) (.seq (.seq (.seq (.w4 189223067116046658 334472719408631134 98173453309027762 250445536682514374) (.w4 189223067116046658 339539397954574034 10351260191204723 31003031389149118)) (.seq (.w4 30476330022536486 23157585581514750 176139686364777378 184581977204133550) (.w4 89440333949765378 85359904516539790 104219784518370710 82828300519934802))) (.seq (.seq (.w4 120547433405810046 84519190406961086 217520081313142570 339539269109488730) (.w4 220158841719559890 312658559057724050 158119502346656178 233844092193276786)) (.seq (.w4 50035117078291762 236090317315573130 303225453647430098 337282989527730530) (.seq (.w4 334472719455033382 335071137326896850 101120832466788913 227370206506324322) (.w4 177965751743486066 233840712308821678 9077759257024398 214142312797512986)))))) (.seq (.seq (.seq (.seq (.w4 207379268453212586 16406210453378858 54396553271646142 49892966561155566) (.w4 120402452490684794 82828300519941290 120547433405810046 205557467884361766)) (.seq (.w4 220158910438909218 312658649252040758 176282081522817458 337982338956463390) (.w4 247627617204378014 231170797176422490 208649590706209254 50035117061375358))) (.seq (.seq (.w4 50455933700081034 230601624120528226 337284041914914758 49611482993859534) (.w4 339677721566319874 338167362065864402 212162551843197105 67493854385871282)) (.seq (.w4 255374810712574866 31032893286455046 214132941350830082 83394605056337278) (.seq (.w4 251997609034581382 205557394835056010 189223075706242570 146060406997722550) (.w4 23158380199352637 16822860912198366 71315920459890 233835613953794010))))) (.seq (.seq (.seq (.w4 337706138416258042 96336471098202162 83394604791301518 330246291055510918) (.w4 205557467884361766 208618436393772322 102252436143940954 296748183289138110)) (.seq (.w4 303224483104892286 106750838780008390 339677721566324082 85358809300011730) (.w4 83394604791563670 205552876372690310 339715474437776554 192465234823681933))) (.seq (.seq (.w4 30470261297454058 50034008976724534 236090317315573130 339676321285347070) (.w4 49197955186501042 239721421195519146 139828087319891410 280706364453622830)) (.seq (.w4 104076221167507398 50035151431075710 50174450128979338 49611482993859534) (.seq (.w4 326169207516370178 339676321397286178 292849890706921170 181770190996314053) (.w4 180786664771881934 9928467810030942 292814637507608890 49194424611045842))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217942233790224422 189223075706242730 86911719407559850 205557309049083714) (.w4 30303978518026754 634136918300966 16680547294053010 170369097257130302)) (.seq (.w4 104783318632831090 176701296322352770 339395091254418394 49329999409777238) (.w4 120543198569236994 236090386166385554 337847489962910774 339539556755907898))) (.seq (.seq (.w4 50034236738577698 337534040011769226 209497958600999230 49190984455366070) (.w4 330250878252557742 26817404309775739 103371704545781022 170371592516731358)) (.seq (.w4 102247715975534706 277474311475762818 337850698156418426 50034236765316410) (.w4 49329999409776010 104222383039124738 326165522421458090 335352457684657590)))) (.seq (.seq (.seq (.w4 170649485391373661 213857663944166250 49475878171123490 67064353169278330) (.w4 49892966573607482 250443891731007866 189223067116046658 326166334170270610)) (.seq (.w4 231171402780317438 339676321517999914 205557334740375590 180744167362209058) (.w4 62424117999242166 307309778592013182 17105925183310802 336720808394433706))) (.seq (.seq (.w4 217520154471896898 67071719174773850 250448633639544122 189223067116046658) (.w4 210618849622468018 212167280871023030 102246079505439222 208645373353338238)) (.seq (.w4 326165449620137314 334473003001386818 49892966538741630 189223058525849390) (.seq (.w4 334507903780719970 224975221165597869 236659013976892851 141655458231689314) (.w4 125196357782669962 97464492503013382 83394604791301518 205552876372690310)))))) (.seq (.seq (.seq (.seq (.w4 285319001743107242 225257207237517726 292528261975581874 292568261215983314) (.w4 309139980121612325 308119913579484962 213578980695541030 310405968988936450)) (.seq (.w4 322541411974977966 224693965042687949 285347214151164471 322506828756099674) (.w4 248198130824716886 58479121619028918 49753246961698522 53276159563597186))) (.seq (.seq (.w4 101970084943431054 310404087766780886 322541412045627958 104779135285666233) (.w4 322506996329681654 308151789821827966 339676201217759318 330388127208023210)) (.seq (.w4 133182691562947022 322506811697340050 241724704661769098 104077788670790378) (.seq (.w4 141659577121841434 125195236681913418 105489870927111602 67485131098492354) (.w4 49892966573607450 250443900321204738 189223067116046658 236378818779614562))))) (.seq (.seq (.seq (.w4 103096483327583670 16262036062052474 27801895911790850 338691330805140438) (.w4 234544416904119302 35545650013211554 330246789497955278 204426740405149819)) (.seq (.w4 171072767413919646 50035151647611434 50174450128979338 49611482993859534) (.w4 205550780494583042 284756051789685930 225257207237517726 205548585839035726))) (.seq (.seq (.w4 338730157396528018 47226118378559713 235670144977541350 50035151647614362) (.w4 50174450128979338 49611482993859534 205550780494583042 224661144261960874)) (.seq (.w4 330246789534524862 299560540959053495 292532947906795290 101684336618277707) (.seq (.w4 172166061101490298 219909092297605146 62001303997585290 177689147307396394) (.w4 110468502 0 0 0))))))))
def a0 : List (Nat × Nat) := [(1303,507597128217039546137320857617),(2376,13423296650),(2412,345768759530379189880708657017843828138013),(2413,5111761491790682148913677454549021),(2189,41874738779992240017138929252704690192),(2291,76169706117056630148833329),(2406,623982232510927921880119509089),(1453,5111721877709425061789674123304989),(2078,623989487025211412776023752733),(842,9627706972717998255850497145349408062688497104570547684011252390334870884412105204434212258659230125545332832898945875320836)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 248197684028315653 58478485963869110 231305242647398106 97466249335478846) (.w4 50316257031161230 49753247134975378 205553421963560322 330249207345518990)) (.seq (.w4 924076282848546 212027737248432782 176705552679249078 181487375895956778) (.w4 97462542552473502 50316257031161230 49753247134975378 334472719393424770))) (.seq (.seq (.w4 247634652580223406 156822286025433718 222724022432498562 104077788649431682) (.w4 281129706569927362 302802201777348626 230744650719107054 64389233015200638)) (.seq (.w4 50455933700082386 49611482993859534 104222383039122782 53276159778038954) (.w4 231307836741977486 288872583494145063 215548704231201166 181484137312884702)))) (.seq (.seq (.seq (.w4 64389232788970046 205552876372952462 181526382903626642 79592442236440309) (.w4 97463521814189534 134797104102311310 176704805266333473 207102238659387410)) (.seq (.w4 49474765711939866 64389232788964730 83394604791301518 205552876372690310) (.w4 181526382903626642 212590712838361721 62001304020914670 177689147307394054))) (.seq (.seq (.w4 248197684119412438 58478485963869110 83388484463036122 50316257030899078) (.w4 330244190946526610 230182435197753430 166106527970690654 212590712816992326)) (.seq (.w4 104788563003646394 230740218277208846 60026598509452158 334468415706432910) (.seq (.w4 330250611950557614 315710477972346622 225538561963009206 50034236643148250) (.w4 207105292431852938 118616725515605714 1055606355862301 277745452596659074)))))) (.seq (.seq (.seq (.seq (.w4 27939610806001570 288870268511654814 118580806523493246 330810697157646318) (.w4 104222382986823338 53276159778038954 231307836741977486 330844189315763158)) (.seq (.w4 128564625491171621 240168526050427762 27802167482456958 322506807401717574) (.w4 181487680953850114 103803975899879854 285601644911863074 115898268931522562))) (.seq (.seq (.w4 102387229460992362 222860959070757038 105490815828301606 291257076203981002) (.w4 216668320540726174 180079193634709302 60026598414033310 49892966573606694)) (.seq (.w4 250443900321204738 189223067116046658 330243696961326430 205553421981391422) (.w4 290385864856508814 276056602770211814 231734365807125362 67484559976760034)))) (.seq (.seq (.seq (.w4 104221884757116302 31038889174964798 71487847465914 106615337039502586) (.w4 315714949149426454 225538523308303542 302802283307532738 209776439984069006)) (.seq (.w4 330810323494836002 189223075706242942 292533076843894482 311383585084712123) (.w4 224273878844249974 60029759510091566 50316257042171518 205550780494579090))) (.seq (.seq (.w4 53276159778038954 182788587631478158 292528446877017273 233980187031414171) (.w4 224556126657118998 83394605053974786 205552876372690310 310153472237446314)) (.seq (.w4 224693965271409929 292532947878748782 134760540214371738 250447641310992610) (.seq (.w4 189223067116046658 16402443694843170 205550776199746302 116468549210186922) (.w4 332636998700438030 16402967871298430 171072767399499710 105914325452397098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 120545333393302938 270963777926928082 249465859139901982 775050694427690) (.w4 247627685926076418 231029183527457442 188349270147406910 70392649417770)) (.seq (.w4 230744324103667802 219205697181260670 233419191232008951 50033961741261710) (.w4 49611482993853834 187821207020836098 178918600098256594 176276343548353350))) (.seq (.seq (.w4 16684129211454366 316595540776913778 93099908207417334 50597878036759950) (.w4 120545333297087898 230324104600298666 334468914148611290 70585048617945938)) (.seq (.w4 280424473017128814 129693317379855890 67491616579720234 50033961758951574) (.w4 49329999409776010 330243696961328386 230324104600292230 129734987072738522)))) (.seq (.seq (.seq (.w4 330246789542124197 292525981371141082 178949870579787199 239046315608840962) (.w4 233419191232039490 77337309386316686 50033961753971378 49611482993853834)) (.seq (.w4 103797576413680898 187821207144041426 190878039613183698 51164775292802910) (.w4 15842709723121502 290417268272732838 176701296174238106 207946328655333954))) (.seq (.seq (.w4 49329999543608102 189223092886637058 106477988193832286 205552833591319094) (.w4 199608269099836706 86489798922932146 118998938975936654 41170665554381750)) (.seq (.w4 320248174094386238 240031018556522962 100419138163251170 49892966573607482) (.seq (.w4 49611482993859534 334472719314261250 129692853443566134 166256533959412562) (.w4 175430226383929346 195422534554685838 213431040402461662 224131637998191382)))))) (.seq (.seq (.seq (.seq (.w4 316592001830029890 189223075706243222 106471077591453022 205552833591319094) (.w4 299422264303625506 316634242583304614 35968137146210841 262269908040090390)) (.seq (.w4 316598345440370078 299566794436844606 129699970172262170 205550780494580562) (.w4 226492178975499434 31036539663352362 247636460541379310 281686579037804466))) (.seq (.seq (.w4 56231113342421906 239747331534424034 105489870956598486 83388686342753730) (.w4 239614934852371846 187815700822690482 49471845086209314 227649160390706554)) (.seq (.w4 166140633204035967 176704732340492186 220753792105779582 330670286097814406) (.seq (.w4 67487244465411294 50034142147577514 49329999397193098 231309267227184018) (.w4 215548824378349310 334468914051098046 289996181264736378 103803975971838038))))) (.seq (.seq (.seq (.w4 334471568380464082 86909355967096254 49892966572563730 129734987072738562) (.w4 123501460508579857 243132491751036458 257763907606487890 100987705834676310)) (.seq (.w4 247635064891842078 290130854083109494 49476286104669122 96336642645624186) (.w4 97463521802128166 83394604791301518 104221884756854150 230323172713112746))) (.seq (.seq (.w4 129692853568742690 57359676027936890 75409159559182 31041277081491382) (.w4 30470802518252414 319263698856780414 27802167472488898 208371092440160342)) (.seq (.w4 236097214953883518 93667161575462654 50035117238592014 205552833553040778) (.seq (.w4 123503112902386978 280427926086426710 93664030666990966 215123652792748454) (.w4 67485131098493990 49892966542804650 49611482993859534 169055490))))))))
def a1 : List (Nat × Nat) := [(1298,554657590310946626484627570716),(2078,76170591677882252536135712),(1213,304927065149561544799422251857470443200529),(1412,9335110957172440400010),(2415,67707225379754226865143837),(921,9445872486407856062602),(1289,12706386584580136905850930841053042093624289484851746001125404)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 236097214953886757 334468914051094930 292526827458340286 305615225068621415) (.w4 231167773778190042 304632613670423490 129695945823032394 292530074568697278)) (.seq (.w4 60026598266307966 205552876372952462 292568261215980434 182747970088540173) (.w4 233418547094686658 230181425918711810 102255996886652670 49329999563792506))) (.seq (.seq (.w4 61715014343395198 49753246948197774 50174450128979330 104222383038993666) (.w4 240986692911178922 278877739181346254 248197684068817610 84659932487556190)) (.seq (.w4 93100414852864574 83388484463036854 120406695917716870 292529198492355938) (.w4 79591346017638098 205128683997567258 265504881897838618 278314982556502938)))) (.seq (.seq (.seq (.w4 176701291932618994 330530772560714250 50034846510817874 50174450128979338) (.w4 334465821611857154 8236254964029190 101261419851087874 215826996664542378)) (.seq (.w4 292532947784377638 213573958853561170 73596642722218 172193264276933854) (.w4 22030031880916334 70586668897338122 294355581642540978 225396114956293994))) (.seq (.seq (.w4 176704805163177490 90989726198859646 64670398511777406 120547433405810046) (.w4 101263790717602706 187821207144044294 157668596566267602 221310407163052482)) (.seq (.w4 335175225674630018 125613669531320338 299703120836763710 96336870442601378) (.seq (.w4 49892966573607718 49611482993859534 104219788878746882 236090386051966122) (.w4 334468914051094930 225397523768187651 226807351104572938 106750881840305194)))))) (.seq (.seq (.seq (.seq (.w4 187824424055675650 265504521144965522 49892966572558206 189223058525849390) (.w4 207386896388918626 265539568049660026 141377672584045101 176703783135812090)) (.seq (.w4 279859714783120694 225250850675560962 49892966573607482 49611482993859534) (.w4 105915167168599298 118753928339064182 199646355828319645 86490606317013610))) (.seq (.seq (.w4 176703783031873678 162208495970225462 100419137909490130 49892966573607482) (.w4 49611482993859534 104219788878746882 105913887270053034 205552833591319094)) (.seq (.w4 103095159322944802 220713064081331730 93811764665459222 181624368206386142) (.w4 187821602106839966 46798837902940562 633793327072402 49194424720892814)))) (.seq (.seq (.seq (.w4 96336870311009658 120406695917979022 207386896388918626 264348291224379514) (.w4 334611176292293098 67490839142799114 334468415706432910 334644836009056006)) (.seq (.w4 223423926072051709 50597354145124738 49753247134975386 330243697025287554) (.w4 117028192065266978 70620228686294 213716569920963442 215831016735834898))) (.seq (.seq (.w4 144754251503403243 70863500985047126 141940656964045734 196963865399594590) (.w4 155872581599430374 103096646502912746 216246975736387846 176701292052941750)) (.seq (.w4 100418558081959806 90425809852237198 65514806261516926 50316257031685534) (.seq (.w4 49753247134975378 120545333297087874 207379779628108690 209072563562291322) (.w4 129453512151868710 157741618229744001 3457386504986477 151084766866774222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 294359210927268002 213716570063704450 211749711005156114 175992248717871938) (.w4 125477106875044526 86625687414448190 122233706518879122 49892966538743390)) (.seq (.w4 65514806261516126 49752400840164766 120545333297087874 207379779417220266) (.w4 230182748728926330 334470743843870518 330243697160689162 79450604344843))) (.seq (.seq (.w4 8234090219117106 190494944339759490 27661438469088502 217095566753998134) (.w4 209070089550635534 236092868662597622 96336642645628426 50597126417483150)) (.seq (.w4 49611482968032666 207386896388920578 198553514344521850 224553240667956489) (.w4 198518330088560338 226525412114474311 228073408614963342 33003978288471938)))) (.seq (.seq (.seq (.w4 170362744782783222 225538703731791722 176704805163177986 64670398511777662) (.w4 120547433405810046 207386896178023314 16406120287377478 283838602747905398)) (.seq (.w4 15552658590469421 290279932708585490 49194025244232610 116890615790281898) (.w4 225534971462357218 176704805163177986 189223075706242942 227617842590319990))) (.seq (.seq (.w4 151084766868213486 16824866710692002 38216921984600946 639892239488922) (.w4 315752653442716554 86625687437250030 332214039145028498 230184823216479834)) (.seq (.w4 49892966538749254 65514806261516126 120406695918503326 292529198492355938) (.seq (.w4 330242017764120274 222551400364972102 170364845130977482 198798580845451114) (.w4 77337309452640342 64670398511777406 120547433405810046 207379856937520018)))))) (.seq (.seq (.seq (.seq (.w4 205552833591319094 166569549020374306 178950579351656242 86487337950583550) (.w4 213860816515042210 96336870416777682 120406695917979022 330242017709985122)) (.seq (.w4 230324104600295494 283842536821822682 26672930382611301 270851450266388614) (.w4 176704805163178654 103797078157363070 96342123175545810 306740510570382734))) (.seq (.seq (.w4 334328429967119578 163996702330257874 26812830352345998 290417835208411098) (.w4 334324246590326378 103796257802486226 86912427872552310 49892966572563098)) (.seq (.w4 189227285013269370 167266524277810463 23155918927627298 227649624275223478) (.w4 106055900371163034 239611447420460010 149114021369029134 236094165604966274)))) (.seq (.seq (.seq (.w4 49194424724556754 67491728307063746 49892966572557994 334472719314261250) (.w4 265542729226589958 178387985808428961 27802493977302014 307449811622103950)) (.seq (.w4 92121823950471910 50316257031161230 103797078261564818 16403109361296674) (.w4 265506492626704614 330246789337648482 279580516288466851 157986882333385594))) (.seq (.seq (.w4 257627529707592934 77340474704730042 16399136712756102 213860691916162402) (.w4 120406142132361446 225538261256575074 50034236818397446 230181554737972618)) (.seq (.w4 334470743663384366 49471200966809350 205550780558673274 279575379394731207) (.seq (.w4 174306465287968450 196963865317939426 219626049877772006 216250033752971114) (.w4 77337309452640342 49892966540314238 85358792119617326 259209043808683414))))))))
def a2 : List (Nat × Nat) := [(2078,1008916279371890826),(348,61151668405574514494610247563405566032),(2377,9298244503818535813258),(2360,4103633876818870664408560170307848281468182560),(1886,8265042160614126657568),(1000,76170591677882252132614173),(1841,31334824687828991316105310355595945320595543674803308505283943781703844750431087048908832)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 48492992021077189 213860691711957546 120546879620716774 208791088585575774) (.w4 259213476415475618 31041848214622745 279577436833751447 302520310142143362)) (.seq (.w4 27661438645904250 288169643441197702 104786638631017834 213854910865153222) (.w4 235671768326537682 49892966538749222 334472719314261250 265506492587513606))) (.seq (.seq (.w4 140849314383465826 31037231189270281 210895128652485354 198798580845452106) (.w4 67489018269076406 49892966537300118 189223058525849390 103803975899876706)) (.seq (.w4 187821207144044294 42686553911269074 27660021182301478 338832205533480002) (.w4 93811764585110054 125615628079795890 259177231019740954 213578688548506886)))) (.seq (.seq (.seq (.w4 299428148544479230 100419137909495598 250443883140811474 189223067116046658) (.w4 236090386051959698 105915167152085394 335876542470357458 265506492587511714)) (.seq (.w4 299601201248275810 279435530939339289 31033576107606030 213716325180314426) (.w4 261847970544157458 86915696529183490 60033680716402830 189223075706243762))) (.seq (.seq (.w4 334468372903431058 213860691711953858 171075344316573002 205550776199748986) (.w4 225397523768189251 86914287679376906 261846248340134438 335879157897299310)) (.seq (.w4 106475114962949338 96336870463311778 49471200740836750 330244195241493882) (.seq (.w4 205556029025625378 225399181625564539 216250274112277882 230181425807039862) (.w4 67490006037501978 49892966538741258 189223058525849390 205553430688763234)))))) (.seq (.seq (.seq (.seq (.w4 140853235771284855 312798214119559089 215545860971892642 49892966573611246) (.w4 49611482993859534 205550780494583042 11048195878233378 102255996882452782)) (.seq (.w4 211990140296174970 196963865463562010 49892966554863274 230181425995126018) (.w4 21437478092216018 73401375513706830 220466948538174338 49329999402178426))) (.seq (.seq (.w4 212408710664099074 21464217484467994 18507643523240370 213858879220940910) (.w4 248053042400921258 83394536191626690 50316257030899078 225396286755243410)) (.seq (.w4 49892966545693162 334469665656084482 189223058525849390 195242946036567394) (.w4 159391779207841374 225538703675953898 230181425888958954 11048195878227874)))) (.seq (.seq (.seq (.w4 60026598230262082 49471200740836750 330244195241493882 205556029025625378) (.w4 265405930198076250 224127613475168809 56511550031990954 50316257030636926)) (.seq (.w4 49753247134975378 330246789401740674 312830701354689826 103659999935009165) (.w4 265927317638025138 312792798327937938 169526836750124578 50035151591903822))) (.seq (.seq (.w4 49329999400732042 250443900321204250 189223067116046658 331235885946309982) (.w4 235675002586202854 225506187552691922 291260014071456598 49892966545691550)) (.seq (.w4 207386896193492226 79028451718305490 333906393539485450 224125298748492674) (.seq (.w4 248339413660667826 210336473575661894 242008219629331130 208784860977889566) (.w4 72973910324742866 83394604791825822 334468415706170758 16404019944431738))))))) (.seq (.seq (.seq (.seq (.seq (.w4 205550776199746302 224275266054456674 157952193256955254 27801909830418766) (.w4 177687918946356026 58478786679604830 85358809300010714 205550776134206870)) (.seq (.w4 330241996241174994 49611482993859470 174348770907329794 150096890029088521) (.w4 211326454884667786 27661438378384538 219626049798738690 178532386873743210))) (.seq (.seq (.w4 248197160149261194 230181425802972086 16402443641365178 265365755046205670) (.w4 49892966545696038 49329999409776198 85358800709814594 120406695918241174)) (.seq (.w4 334465808922381666 102252058362320646 141376898701958522 86487337797229310) (.w4 209635105433526598 50035151468694194 49753247134975370 120545333297087874)))) (.seq (.seq (.seq (.w4 236090385954048914 105915167191668434 10634607771985230 330240819231260994) (.w4 192464967451123066 11333918411399694 60024863063867674 330246291055773070)) (.seq (.w4 187822280938428166 11374759365911846 243127268998190633 299703120836759026) (.w4 10070115810480034 100419138041086210 250443883140811474 189223067116046658))) (.seq (.seq (.w4 330243696961326430 205554306649754458 336013985722734994 11337470540850470) (.w4 330106902363930947 187814524050019110 265504392387697042 50034236819576582)) (.seq (.w4 334468914052400522 27515143222239355 236650106093634158 320258237421918462) (.seq (.w4 104501298331717750 91554256944439578 243410865800547254 339677141756746422) (.w4 68893060032693630 90143883904091626 120547433406858654 102959550969747154)))))) (.seq (.seq (.seq (.seq (.w4 339574582291536370 47787242875855089 83394604844254566 205552876372690310) (.w4 339504090106111146 106335974104733366 250871868225424266 277749146380996850)) (.seq (.w4 91556120781985878 243410865800547254 209072752563002038 209776079229363418) (.w4 67485131098494646 50033802840180646 50455933700081034 104222383039124738))) (.seq (.seq (.w4 334469772965520554 226065834751894702 262835770172319126 261428378119245090) (.w4 104779062392591246 26116891088592730 85358809300010878 120406695918241174)) (.seq (.w4 334469773177195874 205553430471582894 287781906594601342 173466752226367493) (.seq (.w4 236371195245566666 49892966569543550 90143866723699210 49753246948722078) (.w4 233700872389985666 139585331379774754 204566198052526657 105490399215132659))))) (.seq (.seq (.seq (.w4 103800170626359462 292389353205507362 159248945795369154 38211484599918918) (.w4 218645813843656722 49892966547005426 205550780494583042 334469772965520554)) (.seq (.w4 292529112495367342 329826780220792819 261423103892854870 334472719408632734) (.w4 241442717501986886 209215104949754266 263674770569628558 299704370693869642))) (.seq (.seq (.w4 209072391775790238 204568946693578738 189223075706242982 102955745643924830) (.w4 292532952293775858 216808521271908023 334744440332425598 330246789416029018)) (.seq (.w4 266738968886584610 309556626090691482 105485541607277886 240598164653546758) (.seq (.w4 230745956409088374 49475577502967026 50033802819601786 50455933700081034) (.w4 104222383039124738 334469772965520554 226730462 0))))))))
def a3 : List (Nat × Nat) := [(2078,123158725509258),(2347,9298059829291617624161),(991,72846045673932126768152608),(1453,9298167929427777896545),(1729,343041848297103192086028249268301410312203)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 247634802910634105 243446913412047166 308430601678820181 261426484046012150) (.w4 49892966533501854 233704677667050754 207385998630004002 52750301064533714)) (.seq (.w4 263676909548673249 8375489301516718 224266667594022918 247635039120985982) (.w4 49892966547005758 205550780494583042 292530001435626374 330247708372837666))) (.seq (.seq (.w4 264630801287288622 334751501463259342 204568311187311450 292533076843894482) (.w4 217088428633659063 175288578256208830 104924726258761734 152637294627461994)) (.seq (.w4 219207114520466154 226101653528975202 261423103899409390 64671236039709598) (.w4 330244195111208318 299003818622786034 49892966545696034 277789544922289410)))) (.seq (.seq (.seq (.w4 923403057306493 211742796367468690 311389374631188322 277754579671128758) (.w4 68892832547543618 120402886285133974 102959550969744738 299006159494781426)) (.seq (.w4 50034236858635958 292529142522512778 103091376493469399 299709344341753874) (.w4 68899343833303970 330244195177399786 230182482467162990 67493832934629906))) (.seq (.seq (.w4 205552876372952462 261569595678236794 310404087755380986 277755571748798950) (.w4 189223075706243222 334465808922384082 292532952172792686 226805156335361751)) (.seq (.w4 236515974378756302 307905477739974963 224975586038060697 139405209031090734) (.seq (.w4 70864570270287154 305476398570080234 104077780238406318 57780721225506994) (.w4 172483427989392290 121110001229698562 290982030984547718 50174450308159870)))))) (.seq (.seq (.seq (.seq (.w4 85781859301263018 90143866723699326 83394604791825822 102959550918886790) (.w4 299003818622786034 50034236858635958 330387526890096010 54821165811081338)) (.seq (.w4 210620096123966186 216250828383000838 11188967488426790 60026598528060250) (.w4 49471200740836750 330244195241493882 205553422059772402 330426645466519950))) (.seq (.seq (.w4 170367125604208189 224131328792142366 176703894733265902 49329999409776298) (.w4 207102346215624034 204571064191359374 49892966545696034 305054955095004418)) (.seq (.w4 288832426721353850 60030889012175506 189223075706242854 334472719314261714) (.seq (.w4 292532179084973750 303646393595307182 207098326032523446 294679323448121042) (.w4 311384113333343117 9643638380234334 211326330473350950 60030781826212318))))) (.seq (.seq (.seq (.w4 85358809300010714 120406695918241174 292533076843894482 226096233343260343) (.w4 242289801978124066 189223075706242942 103100417453532330 205552494259542390)) (.seq (.w4 49017043608737462 237883037598024850 209775611151587066 49189248976887346) (.w4 103097209155293942 334749508628059666 67493832846678758 292528644176545166))) (.seq (.seq (.w4 199606156184065746 106757874133960914 265927317729778430 248333937587066298) (.w4 77337352351588678 120402547026627250 102959550969744738 242286791110498802)) (.seq (.w4 189223075706242942 204568968229888122 106758207934670114 207097866535636658) (.seq (.w4 77337309456306254 49892966576360114 189223058525849114 187821207144041426) (.w4 2998650767613190 338967737691078674 208790908199313938 261425951420389750))))))) (.seq (.seq (.seq (.seq (.seq (.w4 204569333191218078 49892966545694842 330243697040495874 16263861380162850) (.w4 330249525319902630 208473648707472302 204422050307968714 6829742184303506)) (.seq (.w4 70379576433482 104075976100351542 3312031856660270 231871959474969662) (.w4 204564578782222234 278878220410882910 120544499960061610 176702515945611350))) (.seq (.seq (.w4 90147951270104554 97466085884626334 120406343742720854 61714919846513018) (.w4 53276159778031230 292528644176545166 205557179908039878 211182633752889755)) (.seq (.w4 136762451216106262 37648676369406173 7247982798504862 231865113118834874) (.w4 128007482410212150 197674484768375258 215123738711229078 250304653329895214)))) (.seq (.seq (.seq (.w4 331228318195715466 291266310354961126 125332125913254838 50455933700084822) (.w4 62842404640199566 85363559599379386 58478309801526678 50033802969687330)) (.seq (.w4 86527298232190346 283938829840358217 276200492940332810 49892966545694042) (.w4 291266310389175554 176702515945612578 921550922159826 138978336418366634))) (.seq (.seq (.w4 160651931044745610 492604842639786 31033576137097218 99297240871011170) (.w4 231026829983816650 212444087127186494 225260192239524090 105492825760139674)) (.seq (.w4 50597878160888734 62842262979544474 85363559599379386 58478309801526678) (.seq (.w4 50033802969687330 86527298232190346 915496184781617 232431043886127230) (.w4 285066954521254154 213435451294817434 209775611057734422 62841928008800494)))))) (.seq (.seq (.seq (.seq (.w4 61715173265576890 53276159563211946 176702515945611350 50455933700084822) (.w4 50174450128982926 205556029143977310 189223075706243794 295205590071675291)) (.seq (.w4 292526080342169298 286894785514873031 204422050290931726 247627613195773199) (.w4 27942999486832602 224662402686719978 209743451430920094 308295653958033310))) (.seq (.seq (.w4 97466300666552518 50597878036759950 292533076843890074 50174450128982926) (.w4 176699135820240130 163895725536417490 180076792687043354 226103457586811102)) (.seq (.w4 26113042545059014 215828156280149794 49892966573607322 125194923293090986) (.seq (.w4 50174450128982926 86524643878311170 295233537267669297 295203747374766401) (.w4 289008154186554974 93100578077348950 90143883904092882 330244195112256926))))) (.seq (.seq (.seq (.w4 50316257148739706 291259906672100754 205552494275798306 292388949514226650) (.w4 296747423074949146 236515729399027994 250444999885135894 189223067116046658)) (.seq (.w4 86528578263783122 23016001800837001 214983224614920086 61715173396387642) (.w4 183171466953827498 176134506469591554 120402452490684794 97466983758243106))) (.seq (.seq (.w4 273564267620664718 27517342349203641 287324264850719510 250443900321204250) (.w4 189223067116046658 14992537947448490 304205028122361858 209629191133270650)) (.seq (.w4 310401953022417790 231021435590090670 47505480257706110 330242399823404638) (.seq (.w4 53276159738979618 176136791391536526 120402452490684794 50597126548428498) (.w4 244926762629268890 44278214 0 0))))))))
def a4 : List (Nat × Nat) := [(2187,945862961489598554981207121982),(2078,15034024074),(971,3568456825106668451049544094187094361694797853),(1453,188588702445105156232733208754593302220692111612944409),(2190,623994624959944782647001055297),(2097,9372062992111860949057),(2053,76171218948259847752204417),(614,41875103927747660931007074909840867360),(1943,2687536555881124596784132947897354650063863840),(337,279055469778204857622632540235171750838280)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 212443940900373829 221176726269265658 273530161448165946 85359170085132142) (.w4 205550776134206870 230044352117810346 189223075706242538 163895725710609266)) (.seq (.w4 226104423894946814 284507071247221514 236515729549107174 50035151629916150) (.w4 292533076843890058 50316257148734950 205550776263706002 244926762533587826))) (.seq (.seq (.w4 212021728435315142 219911033838307066 205553447751981022 244927123502736554) (.w4 212443940900381126 308292218020366074 285346698811087090 50035151545767790)) (.seq (.w4 50455933700081034 334472719408633090 223394287607947386 79589465786228854) (.w4 209066980123943154 106757268595743298 83394604825386590 334472719263401350)))) (.seq (.seq (.seq (.w4 85362662111513518 120406695918241174 86524643930738114 16402280409145237) (.w4 296751438995983086 177683507911140582 250444243925928790 334464155098745154)) (.seq (.w4 53276159738973102 176136787096569230 189223084296440186 330241313333644638) (.w4 250452503295336031 189223067116046658 292526080342169298 215127406631886767))) (.seq (.seq (.w4 285316313068412094 85362661955673694 120406695918241174 273568571155748562) (.w4 332774313343785577 330246755120518934 204462659172502454 264384320536650981)) (.seq (.w4 247632732603747566 231170797452202510 209775610877777854 50034236737525742) (.seq (.w4 49753247134975370 292526080342164866 216246370247450710 85362661955670942) (.w4 120406695918241174 237889888133912274 215127406417224310 205547898767871646)))))) (.seq (.seq (.seq (.seq (.w4 167795721424407442 14712030598466798 231170797389161710 215545865080210198) (.w4 205555449226659142 160202794561774762 205272681401355554 225257203033381106)) (.seq (.w4 176699136015670878 273561132346709714 224974473722798321 47646514112567538) (.w4 83394604844254562 205552876372690310 47505139699917994 103944777910490803))) (.seq (.seq (.w4 116468829609464630 162629724945845046 231170797389161710 204427779773896638) (.w4 50034236593079678 49753247134975370 105211350783427970 216253358119002234)) (.seq (.w4 85362661955670942 120406695918241174 160200685732828882 205272681401355554) (.seq (.w4 204428076140402930 105905409066208114 176699136015665562 9647133356299986) (.w4 102255885071226698 176136787166824858 50316257042171518 330246789337646482))))) (.seq (.seq (.seq (.w4 50033802969687330 221417894062392714 15135192022712674 220441346376022) (.w4 151935677411167518 16264313368158102 135574722080342758 93104435100059998)) (.seq (.w4 205552876372952462 131247041931485306 23159998159356646 99293444303821126) (.w4 215821018089592686 120410067693282474 2646406567890274 207942785134436301))) (.seq (.seq (.w4 84379982003636810 2607648785635902 50035018255508678 103803975979042186) (.w4 265926682122986786 125612037551754642 205550780494586182 116741749025046603)) (.seq (.w4 23152246858253170 211042377132611726 98730176529111290 236371186765466374) (.seq (.w4 322506811701795238 50035018233616642 330243697025287562 125475049436160122) (.w4 120545333399981554 131387152354612946 207946204068384690 26108253949862190))))))) (.seq (.seq (.seq (.seq (.seq (.w4 85358809300011730 83394604791563670 104221884756854150 104787987481568426) (.w4 120545333399981554 141377671528683218 262269908257932054 2605093295823090)) (.seq (.w4 250443883140811474 189223067116046658 299704315022484650 2645100818664798) (.w4 226100270619364033 14714925396067646 49892966573607898 250443891731007866))) (.seq (.seq (.w4 189223067116046658 248340225604002986 120403560824507890 307969258982804834) (.w4 175430226383929346 213429249642926714 98730176512071534 236371186765466374)) (.seq (.w4 49892966569547574 104787987477632258 299704314827840402 175470736519007582) (.w4 173043358461663033 332641813422088334 247632964637106174 209769722741070246)))) (.seq (.seq (.seq (.w4 97460790343702766 83394604791301518 330246291055510918 299704314808575266) (.w4 205550780494580122 331513511448773026 10344396792597422 75936431925077162)) (.seq (.w4 120830205496727386 154746041847975298 222867929704759762 331227536560032654) (.w4 224692831199629234 10350650194335714 49469534252892418 61716019374130554))) (.seq (.seq (.w4 50174450128980690 49611482993859534 105211479842950034 49892966532454794) (.w4 86350027673376002 120410067537830010 331545458678238562 153333963900256873)) (.seq (.w4 42016872646250890 92682012157477498 236371186765466374 49892966569547574) (.seq (.w4 248340225600066818 120410067537825262 92717333963410786 85928794462294953) (.w4 121530534306581354 105911215751369526 104082165328317002 60873630390487878)))))) (.seq (.seq (.seq (.seq (.w4 177964330125952714 2329218948601670 224553064328659250 2606764137060334) (.w4 248333933282394530 230038064071778630 86203771100398974 97463620583884266)) (.seq (.w4 50316257031161230 49753247134975378 120545333297087874 334472719314261714) (.w4 226770299582745518 104085021490876978 97469479126765790 292528644176545166))) (.seq (.seq (.w4 180083694515725510 211714016887772882 30758238782685826 103090663596564214) (.w4 54397098856751898 90143883904092882 104219788813600158 291265159319590662)) (.seq (.w4 125191388424906018 50174450128982926 26116912407581954 284470651092804778) (.seq (.w4 226949548820726182 276205831613258202 226101108284660426 93943796089685886) (.w4 250443865960417918 120402435310291266 178531832710106466 189223084296440186))))) (.seq (.seq (.seq (.w4 176702516158865494 205557179908039878 43427115635937842 282921112709437966) (.w4 117171499099817254 211463043599736683 79918875869746 156012554806043626)) (.seq (.w4 282955922345886702 294360886028210462 163895318533574478 50034906612696958) (.w4 101263803407205770 176141893844932358 189223084296440186 105492954783354206))) (.seq (.seq (.w4 26116912460011522 222686893704815786 133211208882261958 65942074072963398) (.w4 276205831436180582 207527668154176598 26116912448083958 49892966573606782)) (.seq (.w4 49329999437564526 50455933684091394 49611482993859534 292532947784371554) (.seq (.w4 334471529677526790 176136791509637122 189223084296440186 312899623740575070) (.w4 160973413711023398 0 0 0))))))))
def a5 : List (Nat × Nat) := [(1634,9298059828743069892746),(2246,347127895602420929947877906217566887739421),(832,316951038064011587517162414142),(2010,343043840678644530009788996538485120155708),(1164,343040851376103877821276469082860864929821),(1143,794819467761297704718176591897)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 22733805360979417 154184861333788566 255797250687834366 183177909447761654) (.w4 236515682422954698 54397098838792450 93943796089686738 90143866723699326)) (.seq (.w4 83394604791825822 330244195111470470 292529889749309190 50316257148736466) (.w4 291259906672100754 205552494275798306 222295556701590067 225674196873973702))) (.seq (.seq (.w4 54397098943389430 50597354050749838 49753247134975386 101270701124683138) (.w4 291265159319590662 125332125913261346 50174450128982926 103659433085572354)) (.seq (.w4 222295569586229531 154043617190809542 124344575487052254 84096144793084146) (.w4 65514823441910482 250443900321204250 330242030448085314 292525448867554594)))) (.seq (.seq (.seq (.w4 125330553918396418 50174450128982926 103659433085572354 120966192755675419) (.w4 221736674143968718 103657861216671774 287324264895286158 16402443718828578)) (.seq (.w4 92114569556462062 50597354050749838 49753247134975386 291265159337936258) (.w4 216246370051368226 176136791461663646 189223084296440186 26116912394079582))) (.seq (.seq (.w4 212558175409874090 276202026249945730 150382737310161026 50033837178036198) (.w4 207379869691086218 334471529783691618 26116912460011522 76113179375641770)) (.seq (.w4 131519794940805313 212591533158760986 154181043354010778 278878220372091842) (.seq (.w4 50033837178035882 207380367907292554 334471529783691618 26113077054216194) (.w4 284470560919069866 160936464278553234 98452279260285862 180076569417027022)))))) (.seq (.seq (.seq (.seq (.w4 50035151453493214 49753247134975370 207386896388916610 176702516119800162) (.w4 50316257148734950 205550776263706002 160970823833166370 314900132630829949)) (.seq (.w4 288726159353913762 160934170685935954 26116186516818830 61716118141732230) (.w4 292532947733775758 125191388321746370 50316257148734954 205550776263706002))) (.seq (.seq (.w4 204566644658971171 49892966533504758 84519190503953666 216253358119002234) (.w4 130786555054330782 499245000623242 31033576291106818 225079332230335426)) (.seq (.w4 151223219584704254 210901875991187210 49892966554867382 105491636054201602) (.w4 307447917422646174 180083694644042122 165263318516307666 34270929410658746)))) (.seq (.seq (.seq (.w4 197102854793140758 101824360979825522 156016317176941478 236654787729104638) (.w4 76071788609864466 49611483125715966 50034060536776854 292526037181990282)) (.seq (.w4 105486529552523350 176136791461663646 189223084296440186 225250850667826526) (.w4 330245518129439266 236652202117597299 25828492377135358 210899260353747086))) (.seq (.seq (.w4 76069460902613462 163898187755618770 50455933684090694 49611482993859534) (.w4 123926378932413610 176136791509633974 189223084296440186 285174338534575454)) (.seq (.w4 278878220310486118 50033837178036246 49472111314929034 49753247134975354) (.seq (.w4 330244195177399682 178534431146972934 189223084296440186 176702516158865494) (.w4 71429692654196434 285209276964868454 90433218817628010 49329999437564526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49611482993859534 330246789337779550 50174450128982994 288978631494800642) (.w4 79173892330329866 285211737888987386 307448183967652422 106757268388781242)) (.seq (.w4 49892966532452914 49611482993859534 105211479842952450 176699698563063930) (.w4 22737850149213906 103941728483476246 276205831613260662 335595904875306330))) (.seq (.seq (.w4 50035151438026506 49472111314929034 50455933700081018 49611482993859534) (.w4 207385616488664418 85362662005348746 120406695918241174 176702516158865494)) (.seq (.w4 163895658010842834 209629178275725959 103941728432497862 67491694019682038) (.w4 189223075706242570 207386767329398114 258367771529251170 151927044341960985)))) (.seq (.seq (.seq (.w4 104222383235337994 160655752510416042 189758702120141578 133492671164909490) (.w4 72974387169137274 83394604791825822 334468415706170758 220615395560325586)) (.seq (.w4 232401482779269102 319405849447564002 104076221027125242 220615395560333226) (.w4 65521184438293798 250443900321204250 292524383568857410 105486529552523350))) (.seq (.seq (.w4 176136791509637122 189223084296440186 215539963971308894 22735484588467370) (.w4 230045503010183406 226100210618372659 215831059497157398 120402452490684794)) (.seq (.w4 125471304351555706 189223075706243670 331693153846499026 40325896777963669) (.seq (.w4 13300059883373698 313217797947851874 260157883872649626 16402443718828066) (.w4 131414426565283478 22592621125900185 318705460697834434 151929294904432826)))))) (.seq (.seq (.seq (.seq (.w4 94508090588864406 83394604790777214 120406695917716870 331234606245285218) (.w4 322119199580553958 22592977724447165 49329999411350402 96725858195412226)) (.seq (.w4 27942952168788934 215402744009788302 220751455793911706 131388274508366302) (.w4 54395836274255058 49471845030234606 50174450128979322 49611482993859534))) (.seq (.seq (.w4 334465808922381202 104781639401540526 122238624249743766 125471304351554450) (.w4 120545333273502022 189223075706243670 274483409020590474 31595572578817186)) (.seq (.w4 30648768541164406 233978490582145605 180079051763421138 85358809300011730) (.seq (.w4 83394604791563670 330246291055510918 299704314983425314 185885310657301854) (.w4 306002494678307013 53276859595559874 50316257031161230 84516536278123922))))) (.seq (.seq (.seq (.w4 103662319219803619 63968261628958614 54396677933699350 49471252280444302) (.w4 330243697025287546 205549681063955262 229478879912894586 266910349734908194)) (.seq (.w4 63967385406869806 236656569987179362 158123183206105742 71567579121255946) (.w4 50597354050225534 49753247134975386 105211479632446850 292525504587699974))) (.seq (.seq (.w4 16403495977033094 125471304351554114 93101527298679110 205552876372952462) (.w4 330246188139610902 237889686368229518 308048577405196214 300130839352115202)) (.seq (.w4 30613575574690046 213857479329514262 225257567978324434 86345646807131346) (.seq (.w4 125471304351548898 93101527298679110 230040426252666254 330243697160560762) (.w4 49753247134979794 10122340402562 0 0))))))))
def a6 : List (Nat × Nat) := [(1094,42373564426171235623665110864315752502),(1141,794810098217242820760152965167),(1164,76170370316953368826822688),(1320,77078319145844038320488477),(933,15643879407186840256681),(376,2810228772745312677269548015570809602673074314),(2188,1272641050697567036390869696559),(2356,623982232510981965075580190749)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 226100270619364033 50035151419147618 50174450128979338 49611482993859534) (.w4 330246789337650434 30648846094509346 236515020729817337 241023027258131302)) (.seq (.w4 163897951439490546 50035018343451998 205554122043229578 278311950344824019) (.w4 22311970732048386 98452395219687218 142499664246671562 319409225398947762))) (.seq (.seq (.w4 50174450128980690 49611482993859534 213859407773902114 104789138416009682) (.w4 93101677734855526 125613982987126158 205550780494586182 289713551050574531)) (.seq (.w4 50174450128984082 49611482993859534 101270830169000850 125615563761060194) (.w4 120545333399981550 189223075706243670 296607212989945554 16396851818595090)))) (.seq (.seq (.seq (.w4 331654469260875574 299704310533003970 50035018383821730 120545333297087882) (.w4 163931009993479890 212024253901119337 278873349806823098 207527668154176598)) (.seq (.w4 97463551857592190 50597878036759950 330244195241493914 205549681063961890) (.w4 318286339632111738 54401501229817442 120406695917979022 292525448867548514))) (.seq (.seq (.w4 216246932888166486 212558914144244638 207527668189171998 207380367781733586) (.w4 9077759134337378 105492954783360170 141796221580679170 50174450128982926)) (.seq (.w4 89443675434454366 230041199346779534 154012119069431506 212027492354692490) (.seq (.w4 278879053523393638 67490946488141298 94508090370885130 83394604790777214) (.w4 101264301557351814 291261680396080902 141798412050834722 50174450128982926)))))) (.seq (.seq (.seq (.seq (.w4 49892966566137182 16404844674356482 22032122757883050 90708259883516538) (.w4 50034953974385390 292532947863537034 216246370247450710 217196078664586142)) (.seq (.w4 210898074992976726 9077759134344514 176699698527413418 85362661971135854) (.w4 102249459681396118 49892966566138418 205556029046723842 73613826893123))) (.seq (.seq (.w4 216109953413618658 158128809616018690 331235885919832602 176699135823511730) (.w4 176137293968903078 120402452490684794 50034906714671962 292529889846822282)) (.seq (.w4 330241016888104658 222973608659064766 65937517040308166 67490946488016630) (.w4 50455933684090378 49611482993859534 84519190485994850 176702516158865494)))) (.seq (.seq (.seq (.w4 85362661971135978 89442348241061270 205552876372952462 75369259911323770) (.w4 50034537402539774 49329999419999626 250443900321204250 104217624149428546)) (.seq (.w4 176136791616332970 189223084296440186 334468914043882846 42292927511824487) (.w4 38358050393489422 164602661178119594 180076620750725974 50033961741256202))) (.seq (.seq (.w4 330244190946526602 291258811472350086 123928285764986146 210898358454784926) (.w4 318284458194343934 210900939609151370 30189039533758462 16402443908746126)) (.seq (.w4 189223092886636358 10065850925387102 123924360293843202 331693196963287966) (.seq (.w4 215407077788163829 123925958022993818 50033837279748182 120545333297087882) (.w4 230038004037788962 10065850983585490 331688077478396162 50316257150444025))))))) (.seq (.seq (.seq (.seq (.seq (.w4 306072527321499026 122938905723737933 198090211880011314 227086712968120242) (.w4 156573619059235270 84093378891288274 49471411194234254 50455933684090234)) (.seq (.w4 265926119518309294 103093889091046802 104226317389341178 83394604936275114) (.w4 156611414797124998 217233808852978365 97465488934109974 50316257031161230))) (.seq (.seq (.w4 120410067537823122 334471568450981218 250448633635605394 189223067116046658) (.w4 53841429012617194 241014565913695522 331657037559041522 49892966569543178)) (.seq (.w4 49611482993859534 104219788878746882 84519190486000930 102254712571107722) (.w4 330240793457000734 87757710932152882 47223279407664642 89448795039663450)))) (.seq (.seq (.seq (.w4 105207047175603598 292529142560524642 163898883339914074 216252864186197203) (.w4 120406313890680258 207385040966978914 54403966530292066 318318788917659022)) (.seq (.w4 248340637802634333 331654374780379990 83394604754206978 104221884756854150) (.w4 230038004156146858 163891925755958994 105765071018566867 105910550077973366))) (.seq (.seq (.w4 49892966573607510 189223092886637058 292533076843894482 194010963674567767) (.w4 209068586246408406 255798788383904854 252977638982486922 53558682674988882)) (.seq (.w4 54397098909566454 94508090370886438 50597354050225534 49753247134975386) (.seq (.w4 330243696961324418 215542042737183550 291261680626243822 176702515945612578) (.w4 104925649561259498 50316257148735422 163891925595653522 189223075706243566)))))) (.seq (.seq (.seq (.seq (.w4 253019746971752842 279157629264533685 133497369859137834 189223075706243222) (.w4 215545989715666090 298760710587487230 222581206439369165 189223075706243222)) (.seq (.w4 205552597252908202 177687694520591650 61715173296904122 50316257031161230) (.w4 205550776263706002 27378308922320162 31456119325139242 208925972110180366))) (.seq (.seq (.w4 106758312314604270 298757081343399870 222578582027969377 216810174598814158) (.w4 117171769603461514 319406777127605954 220612539365269802 103096543345973046)) (.seq (.w4 141796277348408342 176141855290100662 50035241652786078 50174450128979338) (.seq (.w4 104222383038993666 230044352117810346 224553240565975898 254530706743469266) (.w4 493588418462918 145599307618263030 220615064938025926 209069565682844114))))) (.seq (.seq (.seq (.w4 241020845301105510 125471304222179594 104788206293819434 331654469260873662) (.w4 207379268372073306 89440334068910910 49892966569543146 250443891731007866)) (.seq (.w4 189223067116046658 330246789337779550 222266699955375022 211850106930659990) (.w4 163928991258968698 172623186094655381 56509264970712826 85362661934965930))) (.seq (.seq (.w4 197950951763019158 49473567285516786 91554252644746618 176702516119800158) (.w4 49892966569547474 218213515543680258 117032917686747286 13723067115444446)) (.seq (.w4 160089482489856042 1477758677353022 222301651091652702 330241313453706118) (.seq (.w4 128710092011766287 492793828941358 103802047573852202 334468914065509230) (.w4 49753247134982266 330241313318438274 18542729086664747 0))))))))
def a7 : List (Nat × Nat) := [(217,8855509122052323811453),(2058,623987975867855830246018498588),(2174,2810228772745312677270455189573391636971643018),(1634,1135017068938363018),(1164,9150485880551170908217),(917,40047415433543401642680348546937471033),(10,185593902623740623911556098382807850999609510871547916),(131,12454995975644879508044215306038941960161126180318794662133772)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100979193017729549 65797101741083598 68470705881941690 30754317643614098) (.w4 245521580155276886 155589633625624686 68893060065331754 49892966569543830)) (.seq (.w4 70018405888886298 120406695918503326 292526037181992290 216253358065388398) (.w4 205552494172642962 332530621212852966 133211196059621677 49329999437562730))) (.seq (.seq (.w4 49611482993859534 133253295338231042 247628214247301725 103231048892224154) (.w4 71852949677869954 62845325187944390 27937231306823886 238623536219229070)) (.seq (.w4 72974490196052454 178532635818919326 50316257148734954 105491150737966482) (.w4 226097895644136166 83394605017274002 245523645915530630 67489898630682626)))) (.seq (.seq (.seq (.w4 334468415706432910 78885353072789991 72975550976039118 83394604791825822) (.w4 330246291055510918 633534643807522 19354606565916846 226801509802512242)) (.seq (.w4 211741816921981022 62841279400314874 27937231306823886 89161264088288142) (.w4 67491118402181586 49892966576359918 72973893144349294 104219788813600158))) (.seq (.seq (.w4 85362661955803138 275356570358449558 330241313306774454 230041629007612762) (.w4 250451287929329362 189223067116046658 318707138823429182 104078535903090894)) (.seq (.w4 16681599555539166 208368751458064530 230041628894110954 83394605017277730) (.seq (.w4 275358670596932998 26113077054213046 232543663164302506 103653845429068642) (.w4 284505469333605262 103097209065644006 230045631882798314 205552494172642962)))))) (.seq (.seq (.seq (.seq (.w4 332530621212852966 222860220200587205 30758212965827182 50455933684098162) (.w4 49611482993859534 26117011176756482 46382448425673898 3312444365537842)) (.seq (.w4 211182964366581870 17105435446942138 103655426033913350 263535282810980090) (.w4 68898484591200250 90425861393024490 50597354050225534 250451287807165850))) (.seq (.seq (.w4 233696113436330306 85362661955799990 26110478481163670 245519780493993130) (.w4 67489898630682626 334468415706432910 295622665786268475 222832785199408370)) (.seq (.w4 328273367742749498 49892966545693506 85362661955803138 275356570358449558) (.w4 207940435925994422 203305380165264626 250451287929329362 189223067116046658)))) (.seq (.seq (.seq (.w4 23012497245641531 16818982674438158 332782718402760526 245204097388841818) (.w4 207943846169876322 203298422532678898 250451287929330058 189223067116046658)) (.seq (.w4 205552494172642962 163863769059230438 68893794518634614 330246291055773070) (.w4 334469772965519482 137856435247157071 49470951682805930 176136791511336314))) (.seq (.seq (.w4 120402452490684794 216250643700847946 50034236738573214 133253424266413450) (.w4 89300025924328097 105203847463768390 142042036549258094 27520997294803006)) (.seq (.w4 104078098006084374 68893060110812010 50035018324707822 50455933684090250) (.seq (.w4 250448564916128658 233696113436330306 125191444222649634 50316257148734954) (.w4 191758502404883858 142043376574341242 27520980114933822 328273239061760910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100420263226713330 104217649920018458 49753247134979730 85362661955798402) (.w4 105491150672561558 332498168439964390 230042917440790650 50034236711704578)) (.seq (.w4 49470904653120906 205550776263705978 172897561509924555 133208339828119410) (.w4 50034236775797326 49470951637452170 230045632014124410 125332125913256914))) (.seq (.seq (.w4 50174450128982926 332498589151335682 184863989002964683 155025489691352822) (.w4 205550780558680038 330241313453709810 84379123050648711 121952746796388299)) (.seq (.w4 332780591336754094 139405900614015182 104084055056649090 250445244686341254) (.w4 120402435310291266 85362735165017442 275359495231178134 155876846518602678)))) (.seq (.seq (.seq (.w4 205556028997046218 189223058525850122 10349481958085767 278874479411790110) (.w4 175855831857433994 89448820888637130 54959511815260966 49329999402173870)) (.seq (.w4 203305380167093602 49753247134982266 334469661418128770 125332125913256914) (.w4 50174450128982926 332533773523424514 65795714353399705 140669913632280398))) (.seq (.seq (.w4 93099950979483006 262830401579715474 216251661479249790 207386896299003234) (.w4 189223075706242570 229622139532675426 137889545065762719 94370080219928397)) (.seq (.w4 177404605632285642 95352214675722062 70019784573781390 330242056218675226) (.seq (.w4 250451287807167366 233696113436330306 176702516013638946 50316257148734954) (.w4 120404600092820882 49329999437043410 222965692822000898 333167608785863298)))))) (.seq (.seq (.seq (.seq (.w4 78890150691275382 267760762042517622 278876038408374142 233698278218078210) (.w4 50033837308323106 205549681047045514 217054718428389498 6793464873026330)) (.seq (.w4 167551993552635074 267057284749663102 46382448275986462 292100758243843482) (.w4 167548832649517510 27946558855938790 49892966533502858 84519190699250946))) (.seq (.seq (.w4 167512897792841426 74245431147301798 65236032888965114 84092751775208954) (.w4 330242056218675226 85362661955799990 101264297262908822 67491646613167546)) (.seq (.w4 84517566897130382 207383696590441318 233698278218078210 49892966533503994) (.seq (.w4 292533076727764626 49611482993859534 27943157088883970 27520807310170278) (.w4 94364587002372214 102250078180934506 250452567707421586 275354409989507394))))) (.seq (.seq (.seq (.w4 330241313306774454 230045571811709510 58485353551828690 164633451633640846) (.w4 255792401717857045 278876356318924882 207383696409435438 100417858009244906)) (.seq (.w4 93943796089686614 120402426720094846 203305380167093602 49753247134982266) (.w4 334469661418128770 50174450128982994 205552494275794178 226101773961176299))) (.seq (.seq (.w4 330250663329989986 334468914090415762 49753247134982266 274483434775184770) (.w4 212443245365234982 30753058937573170 236659009489672698 68893794564247126)) (.seq (.w4 294078113984088978 224687715936045934 49470904495183714 225110400862979450) (.seq (.w4 176702516061608770 49892966545692370 330250663597511938 233977992291455095) (.w4 17108725484429190 225110400888937026 49892966545693506 148311055541015810))))))))
def a8 : List (Nat × Nat) := [(2364,4612194960921556394001),(634,3040830371002943128495892067779752468061447130160764887200),(1010,163213878037088087838154920),(866,17709887738888586526861),(1580,60453006406305789185040438),(670,76775644883491127588036671),(979,76774169062900434377105462),(2362,76170370316943472014106653),(1053,849335415732618667581561905039605475758374263366263555634320199884817)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 205552494275793013 103800917881987238 332499173164393762 230749425586906282) (.w4 236518821946792830 49475976830452186 330246789401740666 68297207460864122)) (.seq (.w4 89299944332533630 68893575468093766 125191444153961046 85362661952657678) (.w4 89442348241061270 50034236764788578 176702516023592330 283943386955288903))) (.seq (.seq (.w4 99853770104968846 121949821931297346 148271975746180426 224687715971832642) (.w4 50035241652782974 56507662846461322 49329999437564526 292529073934371730)) (.seq (.w4 49611482993859534 85362662005348850 120406695918241174 294077254882760706) (.w4 103800917881988330 31033553691452706 212451993984237570 225114317769474842)))) (.seq (.seq (.seq (.w4 267761582291618698 229620902469377006 54397098818606854 120547433406334350) (.w4 233703526811110290 294077254882760706 103800917881988330 229340556049098018)) (.seq (.w4 294075322264525378 102959679818376426 332780591532841354 75789758793095374) (.w4 121530534306584838 268461958152261934 58205107170643910 103657053820621762))) (.seq (.seq (.w4 287324264895286158 49471200774653822 50455933684090234 104217641329822074) (.w4 83394604934171566 86345646755349894 248335028629741690 330241313450692082)) (.seq (.w4 240597163975576434 120545333399979498 334469772965517010 189223075706242982) (.seq (.w4 128851035574673383 219486557854303862 10350817689933602 287318702780514562) (.w4 240593882620565346 50034060503091110 50174450128979338 250451287807167342)))))) (.seq (.seq (.seq (.seq (.w4 189223067116046658 120410067732339186 330241313450691938 292388910857950930) (.w4 88457940736383098 177541971738562578 273951089649455666 30754304569053470)) (.seq (.w4 50033837178032438 94508090383074698 50597878036235646 49753247134975386) (.w4 120545333297087874 125477678166117266 205549681063955262 142788349338558586))) (.seq (.seq (.w4 9084193188288678 104077780108640542 84517339485244966 287321911325563898) (.w4 68892660579116230 330242039038282326 83394604934171502 233700374043755910)) (.seq (.w4 292525504740271394 120410067537825262 236623671738305890 106332010851409470) (.w4 46233525533868926 774071289583870 25827749381472258 2463002685672330)))) (.seq (.seq (.seq (.w4 298863094094830074 236518727494867370 10351968643520886 77337352447007414) (.w4 330242039038281194 104786191969618822 224972553887621446 334468914065514470)) (.seq (.w4 49753247134982266 236624023910417794 146725972067033206 54403807703407610) (.w4 189223075706242982 334469773142074538 205550780494586182 236510803237052391))) (.seq (.seq (.w4 287318840449893222 332501462603599346 203305380182297950 292533076727765386) (.w4 49611482993859534 27522924910318850 232434754629862114 155592773246718542)) (.seq (.w4 67490624400859418 54959511815260070 330244190816241022 332498700917479922) (.seq (.w4 292533076750571154 49611482993859534 176702515962778882 45958341851977426) (.w4 209597967837892854 210623270108467826 44409560477670974 226380912303342306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 116602166596404118 127020533314161462 38492938120922230 260716199328023438) (.w4 253123929844423070 310403146965259746 307308417084889498 67492724749304294)) (.seq (.w4 50597354050749838 209207717619369370 292533076750571154 49611482993859534) (.w4 105492825872209154 209775499357919234 155588339860088042 209633765449471630))) (.seq (.seq (.w4 102246114033733002 89440733482000666 54959511815260966 94508090373899694) (.w4 233697779883246974 230041628991882558 83394605017277730 332499168905987462)) (.seq (.w4 176702516013638826 50316257148734954 205550776263706002 9359732346495259) (.w4 103935487896659142 251574877048738078 251993052277448438 216252249939319166)))) (.seq (.seq (.seq (.w4 50033837178033054 233697779949569418 230041628991882558 250451287929329362) (.w4 189223067116046658 298197631903275246 166427944783648949 275921276960966394)) (.seq (.w4 61722766706677778 31456359850117498 230744182562684962 210620383793847166) (.w4 40606641866873702 228069603382984710 265782761833825194 47223829207255970))) (.seq (.seq (.w4 209072576563321070 203305448984353142 49753247134982266 53276481685095810) (.w4 120545333398544710 230042556605863634 49892966547006754 70440823393719554)) (.seq (.w4 232434840480581714 27518536390740874 58204291048607106 172902620893087950) (.seq (.w4 85638798266663186 40185636117616434 216176479246150 147570813765491102) (.w4 33004330653650170 288160022669755262 220614124258007450 229338164888277894)))))) (.seq (.seq (.seq (.seq (.w4 67490968108338034 50033802827466662 56507662846461322 103797078131279230) (.w4 209207717619370862 292533076750571154 49611482993859534 330250663495144706)) (.seq (.w4 120410020455320482 149224454519065954 220614373367284450 222583345135947322) (.w4 260997674331343042 125474826194983322 146722007855729238 299702004065175462))) (.seq (.seq (.w4 216531757740133726 47226526461272106 205554122056341306 83394605017277730) (.w4 330246291055510918 139369854040086766 208926942570416514 103935805750970490)) (.seq (.w4 133493864986909134 209916696341578206 177262622646935138 102246071049590598) (.w4 71315822153874 209072331657387258 241016125010286602 229615791516229674)))) (.seq (.seq (.seq (.w4 125471304356927238 47226526510549398 233704746483390266 54397098900395666) (.w4 93100414862034854 49472111273903502 50174450128979322 49611482993859534)) (.seq (.w4 205550780494583042 334465808922381202 90677148343143342 70588425522318710) (.w4 291261259525983158 90989146369102750 49892966568625790 230324104597804290))) (.seq (.seq (.w4 16402670417450202 135499747946731650 2466468721664561 208368365056106138) (.w4 55807122747529206 55840757517977598 205553902994528441 183458262250792106)) (.seq (.w4 55807123585308454 135040693302140570 66359287127411586 50455933684090866) (.seq (.w4 49611482993859534 99153415378904234 267055807515658762 98168072639023994) (.w4 82828300636457642 187817856895616382 275671082266600738 0))))))))
def a9 : List (Nat × Nat) := [(915,60453006352265892191338525),(1085,34714277042934409185130440475730925350723552280580),(1634,138551888150666),(1996,349852314999838930211188530669078994714762),(962,53173988104930121503041881337273745440),(396,4884456691803691011113444065615190895463964809),(1096,4056932583498220400297986134294557),(1958,123718249069370145714670740697253040128749747286762709621675336006587937693708)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 106473684781041033 275678482596960822 214982859447802137 96056331780039850) (.w4 49471754876033426 334468372822558074 189223075706243762 292529142566161362)) (.seq (.w4 226799169212812535 215821421782803691 16396439432241435 55809214220312858) (.w4 135038300923041022 158126331417138982 71567037953416858 250443900321204250))) (.seq (.seq (.w4 330242030448085314 96056361724611546 90425358880803506 140531843369737306) (.w4 292524374978660658 334468372924799542 106474182852676962 205272190806758658)) (.seq (.w4 118156317978859510 70384005480530 330248928148128638 103379834996857946) (.w4 96056331654337502 49471754876033426 334468372822558074 189223075706243762)))) (.seq (.seq (.seq (.w4 292529142566161362 27523806350057115 103098622010655510 51164500389467442) (.w4 50455933684090718 49611482993859534 96337742185833642 178950871143744910)) (.seq (.w4 49329999426686874 187821207144046714 205550776199750946 219453079668460498) (.w4 220719979074618002 183458370766968526 106759531992522394 140533410926234370))) (.seq (.seq (.w4 120543164208449842 50035117326931162 236090386035049866 292529142584117654) (.w4 215087666251375786 235815061476284106 500082372316446 158119515236794370)) (.seq (.w4 96056593643934814 49471754876033426 334468372822558074 189223075706243762) (.seq (.w4 255370807803055058 116787009376032466 221738542318691725 226095610439735722) (.w4 50597354204501782 49753247134975386 98168072639022466 140533410926234370)))))) (.seq (.seq (.seq (.seq (.w4 120543164208449842 50035117326931162 236090386035049866 292529142584117654) (.w4 195381454342399146 27942965093402230 116744381579068174 49892966554869158)) (.seq (.w4 140531843270386858 292524374978660658 334468372924799542 299703679232052178) (.w4 248335028629736798 192994431872863586 308008702697341810 27797430187529650))) (.seq (.seq (.w4 208509201315332562 10354464123852566 77343399557529858 120406382435574954) (.w4 96056361698397146 49471754876033426 334468372822558074 189223075706243762)) (.seq (.w4 292529142566161362 43284544292621218 70392405761766 288161177815024518) (.w4 226101486076499902 250452709452224818 330242030448085314 99152556385442906)))) (.seq (.seq (.seq (.w4 82828300636457642 187817856895616382 49892966572565794 205554306649756930) (.w4 70586728042438778 222262009675319418 219733188876239506 151260796174008954)) (.seq (.w4 63972200149094177 71995121901179086 54401823214736818 51160188043201006) (.w4 50455933684090718 49753247134975534 103803975899874690 90426767675821574))) (.seq (.seq (.w4 76360315976096858 95916272825341702 49471754876029618 106471588852729210) (.w4 205554306765100250 50034236619171106 84551209549104522 84516772465940609)) (.seq (.w4 255378250908771562 96337742186744794 140531843366855990 292524374978660658) (.seq (.w4 120551865941039506 205554306649754974 189223075706242942 23152487340610995) (.w4 308010579809998978 168956675583056430 31736305772337994 330250865331471218))))))) (.seq (.seq (.seq (.seq (.seq (.w4 96056361706396762 178954045390260914 49329999426686874 334468372924801146) (.w4 236090385970957666 49892966545692370 16824865622955266 221705828771365330)) (.seq (.w4 222682727420986122 69314048586351374 330242876607236226 98168072639024006) (.w4 82828300636457642 187817856895616382 49892966572565794 205554306649756930))) (.seq (.seq (.w4 22032122461003898 106754210391987566 298155309075335938 140531843366855990) (.w4 230318405125605682 120404600238970074 50034236767013842 205554895137342858)) (.seq (.w4 84548559685623930 77870014603825 106755898314130290 6273167045233322) (.w4 335175427422098866 82828300588619526 187821206970107262 106471584397600034)))) (.seq (.seq (.seq (.w4 49892966545693238 292529142584120578 31878360747058346 38355791128363910) (.w4 215827885708083858 102249945063424178 122943294982264242 207384349477899702)) (.seq (.w4 104786638798003622 89440733548318098 178955509969520982 96056361706392926) (.w4 236092868439247814 140527904735300274 189223058525849906 106474182852812922))) (.seq (.seq (.w4 267094775730346386 247633969675181217 227790460452540038 492991413683338) (.w4 103794844731637762 230319831108099162 49329999426686874 96340542525350010)) (.seq (.w4 242282728192150482 49892966545696034 338227780324496642 255374518645496234) (.seq (.w4 230319831101016806 67491019551738546 120409109689599374 49329999426686874) (.w4 187821383130095738 338307944800130770 222160930959859513 338263393135696078)))))) (.seq (.seq (.seq (.seq (.w4 140388752055800206 167973312744327054 100982848122851890 70723734172013354) (.w4 105488814229358542 89444066345292362 85359011171338778 255378250808231318)) (.seq (.w4 96056361706392230 233703170117143218 103797147019318238 120409109806909590) (.w4 120550585943003034 267056778115357238 49892966545696034 49470788568947082))) (.seq (.seq (.w4 222265046296757626 38358732036211314 205378948615969050 216671988521572778) (.w4 228072867595360814 32582015125882062 31033584697540630 103093386433335694)) (.seq (.w4 125615550862790222 299708060104727942 280847024688532386 102956604750765514) (.seq (.w4 77337352300600742 49753247134975466 255371340466685314 98167655972672478) (.w4 140533410926234370 120543164208449842 50035117326931162 236090386035049866))))) (.seq (.seq (.seq (.w4 267093495830091474 210479311241154301 103662860379035830 31039528960988526) (.w4 288169406943527662 248331798592560518 280988973357665186 50597354070935390)) (.seq (.w4 49753247134975386 103803975899874690 178950871196699302 208927561097612638) (.w4 255374553009425154 96056331790915386 49471754876033426 334468372822558074))) (.seq (.seq (.w4 189223075706243762 230041697736395730 46380588465758330 27519262297883774) (.w4 317862410156581322 268324592352041086 230600558878726886 267055768817833778)) (.seq (.w4 178950974267919106 187818466972863146 230038674079422866 50035117087459198) (.seq (.w4 49329999426684298 205550780494583042 292533076633003178 280425886061463859) (.w4 163016217286744554 247631216605992886 213612434197351711 0))))))))
def a10 : List (Nat × Nat) := [(2362,74962256154074681384116281),(1958,74960780270420399250415632),(542,601690343485202759268174277246088218099852),(1579,74960780333483988173135926),(1074,435602639783568472896738049226482748088352),(2118,8855337970974845313073),(194,9371846809429847040047),(2403,626458112626428199374153973792),(646,74960780333483988173135913),(588,13423050890),(1634,735081031013875444389715220813371378106508),(839,18963734827021629775876),(1517,1302373374039316305376939876398)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118155995768362997 32588229927046394 31033576107606030 211039010016922530) (.w4 66367361714689330 207102238748119954 50034236854700946 50597878102558090)) (.seq (.w4 49329999397193114 292525397323879682 227473484432352546 287462803439163002) (.w4 102252302931399290 103658986493381490 63548793651398734 125895204561949478))) (.seq (.seq (.w4 50597878102561682 315746580398278042 292529065251248522 67493703904204542) (.w4 49329999396013454 334468913953314050 137853209710331983 104077711416165130)) (.seq (.w4 191336736508414030 63549399272723754 315746318326499054 176701437974745894) (.w4 77337081717660042 66359287026615694 65516051801900414 120547433406858654)))) (.seq (.seq (.seq (.w4 207098381960809362 86774868775212682 230079536369830194 170369329088764165) (.w4 49892966545695502 189223058525849390 315786764109155682 103658161727673617)) (.seq (.w4 50455933684090694 49611482993859534 334472277125440682 189223075706242730) (.w4 180959498529742970 285636896922474473 37654113684495230 180918971170095106))) (.seq (.seq (.w4 331092580050471686 125336317827025246 123922577776250342 176701364960174166) (.w4 85360016185165182 104219784518370710 207098325916656810 311243603559519882)) (.seq (.w4 50034009225372430 82832939162862986 69315409044149970 72975551108287358) (.seq (.w4 83394604791825822 334472719263401350 49892966538748558 205549629603648770) (.w4 215407421289302015 228068667080772894 31032618360183626 308288498408817506)))))) (.seq (.seq (.seq (.seq (.w4 330243697088858870 50597126548428426 102253363857524122 207103299448935694) (.w4 315754053540317602 49892966538749218 122236781513482362 49752401007418130)) (.seq (.w4 221704587424368002 128183567589379642 44972540529673465 241575900933981174) (.w4 75937601040488370 121109932421745614 223568391623216058 144751210554132458))) (.seq (.seq (.w4 67485156869083494 49329999437564306 49611482993859534 315747709876636550) (.w4 299704310513601938 57777873715531102 102246715247106446 60030859139423594)) (.seq (.w4 86770436201055630 82827123873355474 44794489496472466 35678325751094742) (.w4 213435773402284782 106329489884122682 102811958729312650 106047873084889362)))) (.seq (.seq (.seq (.w4 88737703066536566 94507854160925030 83394604790777214 105204440130192774) (.w4 125470668765989754 168255346080424262 30472829686711914 207105421351390042)) (.seq (.w4 189223075706242730 101973237594392994 106196513201916210 220747452910438803) (.w4 135460762469468562 50455933677147430 264940226823523162 311244067282425598))) (.seq (.seq (.w4 243831428810613518 69033252060595758 230045502954609814 334471568243103370) (.w4 49892966547265234 265789310594684162 116886089913931766 493575723096402)) (.seq (.w4 55662623714115586 330247957554207894 334471568243103370 276169578844067538) (.seq (.w4 67489018269079554 257520193948157326 213858170722651985 299285323686543386) (.w4 225256833586108558 125611328679385330 257482432828349802 243830956541413290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 104219788878743470 203020147091907754 230045060765780386 49892966538749218) (.w4 205549629603648770 84376262749100819 298160226822068798 49892966569544562)) (.seq (.w4 330244195177403650 82833647849119866 214948968955192610 275775944010826510) (.w4 84381386615754198 291264089995413418 84093378816054174 189223075706242990))) (.seq (.seq (.w4 207098381960809362 315753482295514762 250307896151181618 27520738545601422) (.w4 123362359246133434 236371186834282318 49892966561155222 207098381960811778)) (.seq (.w4 104084299919722914 334465168718502802 180079051721836887 97461558967867422) (.w4 50316257031161230 49753247134975378 205550776263705986 104084300039791786)))) (.seq (.seq (.seq (.w4 924077400822783 212591030665943458 215827503455999978 102247690186462206) (.w4 89447820229414386 315754053678471954 49892966538746250 330244195177403650)) (.seq (.w4 334468836759636818 292529142423423394 67491303110384011 49892966532450214) (.w4 251610469419128066 222196089368287425 222154801846753397 139402636318808235))) (.seq (.seq (.w4 65516184996484118 250443900321204250 330242030448085314 49471986951852366) (.w4 210623287372744058 292524701539179502 176136791460484050 120402452490684794)) (.seq (.w4 67489018199218438 230181936835134862 233700872290899710 265789370733405474) (.seq (.w4 247636327615240206 493730321599742 30470613298511874 67492750631963538) (.w4 251571406545159566 176142551060777910 189223084296440186 292525397323877726)))))) (.seq (.seq (.seq (.seq (.w4 230037424335558354 70865579644983519 102253312398919658 94508287945677022) (.w4 203297950084172690 49611482993859534 251574687998878478 90432961198757514)) (.seq (.w4 85362734899463550 216250029294814614 49892966545691550 82830332155860226) (.w4 334469661418133202 233985452672061775 103803976012079270 67490646068890478))) (.seq (.seq (.w4 176142550942680462 189223084296440186 292525397323877726 226068566390150866) (.w4 102254759668286818 330245273201481034 83394605017274002 230044549421008262)) (.seq (.w4 49892966545696034 155904480505304322 236516249311451161 224976986375364515) (.seq (.w4 203297829706605738 292533076727765386 49611482993859534 307307445380814082) (.w4 284931156358535410 45113325121248126 211121295268682 31033567546900482))))) (.seq (.seq (.seq (.w4 250448564705624930 298998308033202498 102248982989309822 125616697433462954) (.w4 53271241841123654 207103299448936946 122238624072272290 311244634282466194)) (.seq (.w4 49892966538748686 203021504402756866 205557308809879674 224941193305594250) (.w4 224694540762685982 102247690337059686 155875914733129202 330244195177399978))) (.seq (.seq (.w4 86770857254259538 83394605017274002 230044549421008262 49892966545696034) (.w4 155904480505304322 230879877847519857 219908955034687914 250448564916131606)) (.seq (.w4 103091724242585922 251574688147776142 50034009225369226 82832939162862986) (.seq (.w4 269026638130550482 310396558553455486 216672091586241378 304204920772169550) (.w4 9284935420786 0 0 0))))))))
def a11 : List (Nat × Nat) := [(2243,7564007342318556520586),(1634,138551888298122),(1787,61964348130263064797905034),(1578,7379517376985179889721),(465,981894681674727481),(1107,138551888003134),(2161,6253682538918066941621941710890519849932494667201583315375467868634324812116670054432)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251574688137028365 94366485346453162 50316257148740318 299002989613352338) (.w4 83394605017274002 330245273148261766 176702516057279326 189223075706242942)) (.seq (.w4 205549629524089230 102431914354612722 8099017692616569 85362662131567454) (.w4 330244190817027478 251574688147776142 60034745987569290 292528644176545166))) (.seq (.seq (.w4 251608201674950962 265927317563842273 122239655000743274 233699356187237358) (.w4 53271241784891786 120406695917979022 207098326130167138 292529142423423394)) (.seq (.w4 135040766204741099 197527240373901586 291261611651698170 120543684114586090) (.w4 280461834942093054 216671988525371905 501297880433802 31033576338161666)))) (.seq (.seq (.seq (.w4 106759265518166654 103802468476193450 102256108493932694 103093322238731430) (.w4 57778131399547618 190637485917282634 192040157641646734 255371112615184906)) (.seq (.w4 90152439529412234 60026649806964126 207096719546976126 86771686209950686) (.w4 106471584397598842 187819952840181134 205557308809872874 337842494853417870))) (.seq (.seq (.w4 126317713593276914 178950643642868366 106475114923367514 203020851452380650) (.w4 334465808887253298 120404600235035538 51160836617606866 60026898957797294)) (.seq (.w4 50033686838445950 189223075705587098 213438131487413507 323914156595938618) (.seq (.w4 102246083985348354 281835412729043366 228634632064538994 117026788747191406) (.w4 158929332541134882 231310860570919910 208652756282806695 49369448826605990)))))) (.seq (.seq (.seq (.seq (.w4 171354263661257457 272543921001798186 217941430519629211 209736983176615970) (.w4 96343411645555278 225218106895702050 96341663608807234 50495348733445530)) (.seq (.w4 69207932638925573 69178847386736621 90467338020788258 15131163436191865) (.w4 217447798348418 307165789760061442 235947732827315702 116046054254513078))) (.seq (.seq (.w4 120407554973961466 6403837242317042 208649891538081610 102254102670543370) (.w4 49478484023412122 81283349222198758 189223956220023038 47081544524205406)) (.seq (.w4 209215963937710950 209635221336433070 9781588597872658 228915896603056110) (.seq (.w4 116884595057164334 272543920986066174 149498451862293338 61716496281832250) (.w4 238761610820390378 217447798342126 203864864149274626 43699391965110810))))) (.seq (.seq (.seq (.w4 6403837138770482 209776083552895706 213997718533642010 50458918714409010) (.w4 217372622138969314 120404153504699650 158265865150367114 215400162807846658)) (.seq (.w4 171356939569272806 234226929648080930 327715842568430050 305232745251018786) (.w4 171352455751473409 71878501409250 244956817562735526 217372592098845190))) (.seq (.seq (.w4 78748097882330370 244990683570573714 71440372669245 117030843218469794) (.w4 305225864739622138 57217264607241022 171356492945102826 311773285731866658)) (.seq (.w4 126595847032998874 63407639471524118 211319630228816246 304632996034585282) (.seq (.w4 281827308193520130 217379051795194058 295375950003115266 171352455737841921) (.w4 217378403152109770 6405078398211330 328699067924783623 11470635760682002))))))) (.seq (.seq (.seq (.seq (.seq (.w4 255227437312573814 248620394898070206 207949326387582898 216667109285239602) (.w4 189228186779716858 208086941485829058 240913926403464770 279716808230900313)) (.seq (.w4 32869794885869562 266212468974748078 43706190659256814 286055639043080194) (.w4 224694394737858490 213997718533642010 217372622138974726 120404153504699650))) (.seq (.seq (.w4 187225397255669130 201748725244169550 253689199136016894 207237697619692894) (.w4 67627212921544275 37621108063015602 117031461686412582 133919894705903650)) (.seq (.w4 71393128023294 116887047701601862 43840799435462690 179658328594809558) (.seq (.w4 159106988363155714 214134380172745178 105910734768380010 249740078889670402) (.w4 295347349605914546 116889959724030474 298437518604438782 189223299231980094))))) (.seq (.seq (.seq (.w4 60168126045659339 330701025227646134 12174263058504913 235946800807615570) (.w4 288027011628467418 14004029942765602 42292356364704686 493330684772970)) (.seq (.w4 38211389877452818 41025966792082486 218073479310279358 21752182065398134) (.w4 326583783625261570 296466665499203534 214279799076624418 159106988363154746))) (.seq (.seq (.w4 232006529327891678 228493791516370102 298437076073652426 319129305249946174) (.w4 189228186946833266 297451643206017227 49752211877335922 207239815002654998)) (.seq (.w4 213429837982242383 75089581305701182 295345313952896890 231030326249720690) (.seq (.w4 231307836973455394 49475719164764363 231870151049421046 36663488208113374) (.w4 47084276914652090 35115341455103966 207244286040545802 217938574363662706)))))) (.seq (.seq (.seq (.seq (.w4 231302395247007718 120407554973827350 295375924155719970 280288300912286593) (.w4 219629382545899854 116323908619798578 211323113551498494 13166743271743954)) (.seq (.w4 284334504935498398 154460911904034270 224134137797348314 207239067863029326) (.w4 234262778707384690 298437076274192834 179658345887536386 46094785213171970))) (.seq (.seq (.w4 224975388676006758 221176438559410262 231030326026903122 225260295327390066) (.w4 295344102779852846 280279006775279926 189228186779716858 102248897227984222)) (.seq (.w4 5559133095239455 18085345204830770 222858592385827150 73823884500211806) (.seq (.w4 103655434428942422 217372617843477734 47086281868678402 211185713237399318) (.w4 229198350827454734 208649891538082034 306459001448503234 298437518655815862))))) (.seq (.seq (.seq (.w4 272784633475696010 278457493749828410 300265198847722878 281833389776640370) (.w4 105911593672448430 272862019122700578 127164410343790357 253967409936664174)) (.seq (.w4 162067243205985298 87611657340518402 89587909099721638 67766610370954654) (.w4 300264515947923330 213997752902293874 120409238694600266 236374386554244450))) (.seq (.seq (.w4 105484257368115547 229200163340486518 304070535674009390 298442161464084826) (.w4 117131346515531010 105483819160508338 192604654037047062 300265482299050482)) (.seq (.w4 213997916111051122 298437522809101898 6406126478234882 215970048131696010) (.seq (.w4 213711926960522726 233279381582842710 57500616567624454 189230660825712986) (.w4 306491260733299262 176097837067078153 4366987366370 0))))))))
def a12 : List (Nat × Nat) := [(1344,1638538),(354,5111763973113140841522164870414398),(1129,356565421552540081286207905797),(350,36225519827620535905078787349825323040),(684,4422060525833249086189083074240544),(358,5111707022430503325873548764381216),(491,783661521749385233),(642,60452711150265839122653201),(1054,343040851477580311114395603711379710132272),(2155,347128061674803162788896737804313762717760),(1740,347128061674820491833199246903618721808414),(2168,344185718928231400170703814673),(1940,40047415445927939416856189006846312478),(1062,5111511406141380745738424563761212),(1130,2810083113281050068706185172617910143144026126),(2349,4888645076888724329382186308542604),(1812,28913528472769040757795136768449953806),(2233,628915554852143279715903725599),(45,5111763973112993204519180410814526),(1938,4888568330349350424778688080117777),(598,343044673271751901227114836539255565058080),(2177,5111763973112993150459486839226400),(12,343044673271751901226635140077962785988625),(1016,89398980173917441562487387721970049054)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 67203660427890657 213995718165733718 1765620261787662 236374386554244446) (.w4 306459001193432458 53134992736952095 67208462190188966 120407915921870818)) (.seq (.w4 240914609266041122 214419686183996673 104921672558384830 201755064425974710) (.w4 176141035049256822 212311548718812018 240879192989965310 120407554874081590))) (.seq (.seq (.w4 49898653297479010 101973662699952046 280285732654876258 213431975801749686) (.w4 104927539441108282 201751611324439918 224694394793173238 230183513240967138)) (.seq (.w4 298442397579806306 6410064789576254 280323244818240770 49470848708189813) (.w4 213709929817245282 208087371167238998 280287987496065510 298441057461019142)))) (.seq (.seq (.seq (.w4 49934941374449034 215686555570870077 6444514878235758 215546337544442225) (.w4 189228186933205042 209208567947759987 103090697957611646 224553240615262022)) (.seq (.w4 10909915077220162 277187278742030254 189228186778800106 6826775355523154) (.w4 157169592996005166 101125771722953837 266208079591181050 235952049458976534))) (.seq (.seq (.w4 229195597561405138 208649891539654898 105911593710720962 6826517893286838) (.w4 32862214311837862 299706256133791738 49895165512060258 233276984905864555)) (.seq (.w4 192887876983526150 352593428946498 49894637493355430 81987430830675202) (.seq (.w4 220608068208756102 209631634983690582 90430822233348114 277185603673981238) (.w4 217372592098844234 69214873472540962 207949326576329633 300269571161262842)))))) (.seq (.seq (.seq (.seq (.w4 116889014786136434 253682542040911102 189230660618357666 306496951524465214) (.w4 8942308838677697 229200163298417202 304068572931626798 236374498230863790)) (.seq (.w4 272538341733376290 492669492333494 49894637493355434 78749923137656066) (.w4 223704756954794050 82685175169357934 216953888785768146 228634632073321526))) (.seq (.seq (.w4 32862214311844086 217372592098844358 288020277089468498 255093802879128834) (.w4 224975345703653526 105067443623232798 103517862341448610 106752402224649210)) (.seq (.w4 71708668827475154 102814350978517618 253399383281698174 201749025712047778) (.seq (.w4 281829940735450254 253682542053628466 46655467394105690 231303820931694602) (.w4 217372592098844358 288020277089468498 86629698744159138 320918795835218290))))) (.seq (.seq (.seq (.w4 106752402332263230 253540421417505902 217938875005994202 253682542051919814) (.w4 104784946618635522 70053607508610446 10914235909085073 281834605273090906)) (.seq (.w4 215264961534042990 306463094356515174 217372592098844358 492669369781650) (.w4 213009386497180586 49897214385129062 253540120778940935 213712893483881582))) (.seq (.seq (.w4 277611896541484822 215124108079858038 306462235497142058 46662219166583746) (.w4 104787849761718282 306496951694722442 10909674577794941 281829343797647470)) (.seq (.w4 215687955670049646 70057859614841186 225538394337911017 272822741658442786) (.seq (.w4 143349590893206078 213294164237946082 215928629543507202 62277960202914618) (.w4 253399898818545022 230178299145295810 122093501612758958 492669492333494))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57635199352898474 306492588007953770 103515439974652557 259595913017886962) (.w4 170927215105480802 60167116680268650 147289514932115730 104503742086977118)) (.seq (.w4 235952848395896586 83671080474711994 229197324238264894 171355011174703570) (.w4 57641354055981290 12174263221295014 33006160097771602 49894637493361706))) (.seq (.seq (.w4 189228186778800106 210060533670714946 189228186798852358 137613056505878282) (.w4 120686122412873169 137573392570320254 216949855609489598 213716702936505754)) (.seq (.w4 32588238563115010 288019731644482858 235955773183688710 25684993237388214) (.w4 215686843266440470 116182338047252834 189228186779716858 49897772645551042)))) (.seq (.seq (.seq (.w4 87332557435604327 54115082589636946 270681774473807366 196578177138099966) (.w4 233841953587272185 189228186927044050 216776803844561470 54682512365654626)) (.seq (.w4 353387859345602 123920361542197442 104781613717725178 217372596368381290) (.w4 120407254393493410 192918495806033250 300688862995223461 328977536439223714))) (.seq (.seq (.w4 53557750609287674 101269021863255566 236374944798283682 196580973208209766) (.w4 52432838355261941 235952487344180026 288027011713139622 102251783309566278)) (.seq (.w4 105913277367784810 120545333314128702 128422981779104263 246088288300368318) (.seq (.w4 352374179961758 286056145842798594 117026788829364598 279757636383873058) (.w4 266208131153206709 32862205678787994 235955189028033518 35544464532900790)))))) (.seq (.seq (.seq (.seq (.w4 116886029835114306 101263855010781218 84660812755572490 352845536663482) (.w4 308574143979658162 217798116141760886 105910734773354942 219345897702886206)) (.seq (.w4 82685259772043782 156998202412834546 34552477468137274 105490987452399626) (.w4 119847147578266534 270715411666903718 15695350253945102 105913277394001550))) (.seq (.seq (.w4 207523201361709886 306458464536694114 103934916719051199 102809137045903170) (.w4 351846116297638 32587929234120898 288027011713139622 15695427632701766)) (.seq (.w4 217372596545722298 189228049326083010 236372290444400394 105488834850163046) (.seq (.w4 206821734268602110 306462531851327746 120683918924911874 101123005929136647) (.w4 17521819676908954 212100568383918 183038477640467870 105489948047251106))))) (.seq (.seq (.seq (.w4 228910609533174490 306462862563547486 120686075124320614 117026788645997794) (.w4 101263855010781218 67874337814025994 295767041119422766 253263185693023331)) (.seq (.w4 50316016543140506 52426481850065918 199115394858293154 213290831213434245) (.w4 92966290658137346 179512176124561974 105914123362699130 223705495646669367))) (.seq (.seq (.w4 292247624495470906 89722655022189266 57070569845623086 122375826760336974) (.w4 124065733323328922 211600761579309622 104503501627916386 7673841784658210)) (.seq (.w4 8516042075085238 492591971107738 71375944621466 160799781226875726) (.seq (.w4 219347624324965106 301817619211294650 272544779885939942 230464219313540034) (.w4 228635851850712050 3483 0 0))))))))
def a13 : List (Nat × Nat) := [(1016,328071418359750572307235536882346836975646),(45,7527172397666952937536),(1116,3780319355824476045716378796872459694522236945),(491,45198640425017489029154251175419707409),(497,3033229418086136369238636965956786851016081425),(354,76171218867180758660284478),(977,40925480507153916816504017730518200650474061267003),(1955,66632665040314434782565350160316113035),(1370,2810221964439112571693025477058717148927754270),(1396,2810221964439376255399389220201887884531998750),(1987,19914922463428790422707641306826980008852652810256),(857,5111763967672310453366190969978942),(1816,596758130854628060079785902220),(1414,41875570507361162418909939245790666891),(1377,61662596367273116432769178),(653,40047780601105862114910650963030278283),(870,12656114587386546265283518364214993371349086258216305042915357)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 49897935953268121 249748466799842562 274233823206507834 104786814721001630) (.w4 117026788651634062 77658886550657058 199076916056234005 228634438835177630)) (.seq (.w4 207523201361713398 162027773424240010 50322798468860346 91974012487403854) (.w4 207523922932604666 120545333297092526 99680000897391166 214279034482394454))) (.seq (.seq (.w4 225678242910242646 93945157640986978 49471278083672654 53700292037510566) (.w4 105913277240378990 213293996730026814 236372290444399874 266595723077945702)) (.seq (.w4 9226120330020134 105488225963150218 122378940757908994 116886029808639630) (.w4 212868541620230178 120547433558513418 228910609368029758 103943265051973990)))) (.seq (.seq (.seq (.w4 351846078415014 123920361402078190 256075057944797178 228775356687254514) (.w4 120548872252754362 103800406799093086 212873768544046438 120719103395960066)) (.seq (.w4 24989693834363825 261983618545292962 233278758614538754 304070192136524550) (.w4 217372622138183014 120719103456515330 11471129684812925 248622567852671974))) (.seq (.seq (.w4 317434841884593050 323908929533445622 217372622138972182 49752357938465598) (.w4 63690046603074706 25021863336941922 33325375149774293 126600438168101829)) (.seq (.w4 317014291547623766 8515672503426166 37928755259572786 217372128360341710) (.seq (.w4 322260641328993538 267197631392973293 213713447441735238 256107446128187954) (.w4 322259438845238313 323213157600139477 13166769951540226 279716048213582790)))))) (.seq (.seq (.seq (.seq (.w4 178526266534467674 215683291232147490 56656053961427318 207243804997257498) (.w4 33290190777816842 223676887982999314 122797201912565634 60446762041279790)) (.seq (.w4 288021793329447846 104780819106306054 250452193969769870 301953791024892614) (.w4 215686843130779394 189228049441167714 120685508014970634 47083203281849031))) (.seq (.seq (.w4 212730849287280670 35117093749853110 179514323797844935 120547991799928358) (.w4 216421016269953598 226947023406700697 246086651895027742 245941211278281598)) (.seq (.w4 297317004551594138 234542256509487922 83817332703697962 95211365493970678) (.seq (.w4 120408134950126974 297169266145691166 297875607923264474 8517708461709214) (.w4 17662969267160090 633441139490826 101123104712754238 284361613543411622))))) (.seq (.seq (.seq (.w4 207523751120801218 212868412629780242 83394536201586058 216387670329853318) (.w4 207523201361712898 248228706579056010 52426610821760501 140990275192298494)) (.seq (.w4 210192175462422977 163572883714411402 54257065659011202 91409735538509190) (.w4 256363009659443150 24559746175926386 43839738360692978 253688653612254270))) (.seq (.seq (.w4 217372832581754362 228493645450385314 148698331575064466 199496899536291330) (.w4 9506259425891238 140955116756208474 189228049326083010 84660812755572490)) (.seq (.w4 123928361953368414 140951148026601798 84661173633619942 97042172677790270) (.seq (.w4 49897772727474082 226663958157954406 44968434386930618 69600101830689518) (.w4 256785342177282970 249746260371116138 223707690245625778 69737777063334210))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49475749269014810 196683008674301318 224834719970173306 212872084823411962) (.w4 213290831235847946 97045522816239202 196719507329582866 328698165761349513)) (.seq (.w4 236797337740447262 234401544836418494 33567009824377090 70379663065414) (.w4 54257065659008542 297309101862749618 49752229253816566 104922441372736554))) (.seq (.seq (.w4 67344947709019518 249885722127570514 216391621620211594 120408134764405010) (.w4 105908037390767574 49897772749491006 57497773112757074 120685357859017986)) (.seq (.w4 213434394917377495 13588321142246334 90854288663445514 213711385846810958) (.seq (.w4 264383066371986414 120548872252760338 230182164634867686 100841371883214766) (.w4 189228049326083010 97077365574014730 13585658299357701 234827012639104398))))) (.seq (.seq (.seq (.w4 270012613296981046 216390410352399954 224411154522507026 120685508058882498) (.w4 105906482647602954 49934941374450482 39485101126656913 116041136737026778)) (.seq (.w4 48349960936033530 157805592859714154 300271160423681482 91275698046703658) (.w4 77056315410417974 320117349422138758 207664784809199358 233000363336472482))) (.seq (.seq (.w4 224838151558856886 209040369623569666 198616286369219030 16536975066078486) (.w4 10491506964403458 120688753967601646 16536975041829106 189223092977731902)) (.seq (.w4 185287282597266826 5840814275107854 189230342774915082 209770431273933583) (.seq (.w4 43706427174229794 32862214310665258 224659554988793850 189228186879860546) (.w4 243694299233160651 185287467427532234 5847943919114498 288020272794370242)))))) (.seq (.seq (.seq (.seq (.w4 189228186747997090 9218809149490570 327708764248281210 48353047973038390) (.w4 277188842210268970 104785354355179590 213716569889771642 116042433650435170)) (.seq (.w4 272547511552514082 281551724632311178 116886025413140414 148448640628755710) (.w4 206540126195096941 216252765251373882 298440477749873590 208368378016893830))) (.seq (.seq (.w4 57917266962220018 148414293645661442 44826189397663087 45536881840168818) (.w4 38210243121184786 116890724226106422 44793931042330658 312508707565798586)) (.seq (.w4 71487620842750 259874858311032390 264382194529406322 126988330798618658) (.seq (.w4 634562354414658 127051925142044682 45111409462546849 273382573277905870) (.w4 218081278786733186 219483989549588054 106335103205578598 67203737752116254))))) (.seq (.seq (.seq (.w4 176982779689371022 217372617953582446 230464146490597666 35542574707975230) (.w4 216667130817746762 132055039270260858 361827378727770 324330544887959006)) (.seq (.w4 265087849204094738 209775838528866478 116885561538842746 120545333297092642) (.w4 121112675998993286 101121936278619582 176563509276902798 270008090698126246))) (.seq (.seq (.w4 271978342310806590 83251457833767334 225256936645400310 217372128355751918) (.w4 213295981092479266 328131986198304002 309980718924531082 327711032082241314)) (.seq (.w4 96197042192618754 206540104755906706 208368253360612482 189225343540601918) (.seq (.w4 185287467395943330 5846908831996162 125749948720677058 104788206481640946) (.w4 217371582653603182 2533210789122 0 0))))))))
def a14 : List (Nat × Nat) := [(622,41875570482598432476714633614320697489),(869,4460492085210630372994827362876830937802088512),(236,72846451520340339364987037),(870,1962618041751406605102519243308091182506180613),(1819,1962618041751406605102519243362137126813696005),(2289,2620616625602838177103888967894629102484054046),(1537,72846414631351940866515083),(354,9298244490622650548286),(857,539789010364148634967425376285),(2331,623994322876180944413162438720),(2274,2810220599321575425848418872962250893269671966),(591,60452711150309822876205089),(1731,4868273528044834141744910192328721),(882,76169706035991836856426543),(1708,343044506753122005666246150713788674203678),(1054,72542928577147947519959057),(983,188589249827981087400571080192119200724316883427917871),(1846,96805827598392027606474922921563966597653768569967035897429255332005839241263),(902,483222230967849838113159472950558006313001),(42,41875550153145595215527892270656782367),(1467,1544939606172219724681128745593974623990139304013793189918),(589,23021327187758291968658402452101323231199677120574)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 328133132852070709 25690811888534922 126986621311454434 50315316687077834) (.w4 272121837420871810 38210243320283154 116890724226108674 234540109016796510)) (.seq (.w4 213857285990061730 39027559467386322 101824773524491114 217377350925484050) (.w4 218074067597203978 300688781611271263 212171601480450506 141093040817111330))) (.seq (.seq (.w4 50033828573682326 39482266569475454 52426636657101750 233842009333240586) (.w4 298440477824325670 265120581007906050 217096047791249689 96730230340786214)) (.seq (.w4 328840277829821334 178815369333771622 92115596059679902 353370628621614) (.w4 105485489942760934 253689199231304614 116890152990089210 120545333297092642)))) (.seq (.seq (.seq (.w4 159948514328878447 48065939069273102 192745971250698542 218501614386746198) (.w4 50321162047915534 13160289007109586 217094037822440154 217372600688777254)) (.seq (.w4 207661254551082242 15411148184159218 45388847164883450 32862214311838746) (.w4 320535511949024903 26254677864028102 320393086373266138 218640921883903074))) (.seq (.seq (.w4 185143286234685062 71616438534310 32587929067388938 288027011628467110) (.w4 100839495132711842 217372622138969314 328138561690738242 82971086785938826)) (.seq (.w4 33989235460709743 218076793740296522 39203656425999286 35114357679916090) (.seq (.w4 132968268530129418 74382165809499661 137438629407430458 232429209750280018) (.w4 282672450100461578 288027011628467110 213855847032229570 209071932212582470)))))) (.seq (.seq (.seq (.seq (.w4 189228186779589998 101262145743162718 224941781485819662 46656751873756686) (.w4 25403127662450942 270013974628207498 104785397413776634 212443404061448714)) (.seq (.w4 189228186962821410 167130644379370439 325596649626075842 25403131680849938) (.w4 34692845326501378 74438271769610 218074084691088294 10204505238609398))) (.seq (.seq (.w4 234540100525555866 117026788645866402 217797038091343906 34024810596079550) (.w4 117026788832909561 38640182452361250 36944597863564426 32862214311838714)) (.seq (.w4 236624573666238458 212453175212970638 62985800671369150 325596490950943783) (.seq (.w4 72975370729888338 163750749966108062 125893516893554290 50323635789302270) (.w4 3739213740443838 219758458503302 105483149102219266 253680329960653730))))) (.seq (.seq (.seq (.w4 52426636441886714 217798116070463994 120409238694600046 49901453616156002) (.w4 258578041202742530 198933949584442882 52426636464168566 230463411964021566)) (.seq (.w4 75087420940125127 102250129891203238 271985240291475818 301107875663644850) (.w4 270008447005557806 272543920986066170 213857286002251534 301150198473229298))) (.seq (.seq (.w4 119701702854909109 52010432717589326 50034228007608202 218078139292386686) (.w4 297317133331399894 272544779874671114 207661254575197534 218642721345181614)) (.seq (.w4 301144078144832498 74381311102754409 26254269950925254 5850383387796278) (.seq (.w4 71616466583746 105483952261103626 253684238381155230 35541449507807226) (.w4 117026788645866290 213294001080571938 213857285989537026 82972838988027930))))))) (.seq (.seq (.seq (.seq (.seq (.w4 33995243867415662 82966272256974190 217509941017615727 301148815580528902) (.w4 130118218500087613 7538077980236238 3870545101004658 33567009853609798)) (.seq (.w4 9499795496960362 38216612557425498 117172976631225874 217372617829064186) (.w4 213712992259740930 48349853656488026 313105896902429602 237221474086355857))) (.seq (.seq (.w4 105483952272906294 189228186711564994 50315689266878398 50742287752300378) (.w4 220614600882194502 210059246403000122 324479795028236974 39477267063577038)) (.seq (.w4 288027011628474210 213852089126036162 301114236705249350 189228186779716858) (.w4 213716213386124866 213860660849776730 217798116070463558 96196286564377282)))) (.seq (.seq (.seq (.w4 69315560281802898 103800715995187230 69355430572267438 273808646964447509) (.w4 46058691552282802 74522847494346306 69313318438897430 145033626246515526)) (.seq (.w4 8516042075079402 70379487698174 288024177014145958 235954424667250554) (.w4 35544464303000502 120548292462191210 219345897703017278 69354172262193070))) (.seq (.seq (.w4 102253703132288837 161221525345206402 16120827162467894 301251791460433934) (.w4 116890226009906330 213718193447966754 213857286002248582 66926243305981278)) (.seq (.w4 54678032544106998 300267140401006086 209630780317570154 312511787069020286) (.seq (.w4 272678885870077054 48351245120504930 69319593392543678 189230660825716770) (.w4 313077236751996686 49901453415488878 63826742405793715 134202835406886806)))))) (.seq (.seq (.seq (.seq (.w4 276479034356075342 352215265771762 316871462232457230 213859064152924154) (.w4 236517597674412102 313077051933923566 265082175515072602 189228186779716858)) (.seq (.w4 207659686939795010 104789120214599990 33994754438663526 206823740173128458) (.w4 265085637269460982 328135228761246526 37366813626697098 203862849913422530))) (.seq (.seq (.w4 208049791199943958 37406762316405998 106757972813748449 211324041205973738) (.w4 8796585072861470 104779216879815514 217376792684469402 234264582575560634)) (.seq (.w4 207663938869072058 272543375517221926 46521559098097811 67204124227343806) (.seq (.w4 133631755071194066 297313345167229178 234828524507830326 217372622138968994) (.w4 207663938929757538 133668648897283110 26251980518791717 201330215021644046))))) (.seq (.seq (.seq (.w4 67204648273385682 235674031984149886 207665197253466030 120550311147537446) (.w4 77941701599103142 279577398120880353 101833212882390338 260441171337093910)) (.seq (.w4 116183171156739862 105483887931231486 44966651883619426 116889006136688642) (.w4 493051519506466 353267510477738 5140996664656806 150666630456088982))) (.seq (.seq (.w4 208790908222773182 82973066809119494 316066989103981678 211325273720823561) (.w4 64675698637214478 76914547129780502 116183171134463590 298437522950789154)) (.seq (.w4 260054727293736878 317434837589631905 3489886522772730 217376998696623325) (.seq (.w4 260478223972242690 76916900763607297 76954559197157294 235530889103740641) (.w4 211319686035212374 260476746551591162 0 0))))))))
def a15 : List (Nat × Nat) := [(1448,37782289449634192492306437),(279,162093448700823997280381247136318050602941433925894929695413370909),(82,5887614534396529469032790141135915308927909904),(944,14616443791161695915446662312689980902087332167696),(2251,5152356033651138338352025052069950),(241,7564065896261813002385),(2139,72542928712245490980479005),(589,623982233212039314563360358462),(1070,386279307041235528175380062237),(265,67707225244629192795217949),(36,279064775490000066727952637382044988997694),(949,1256796018909151550078127934854335159304627739937950916637),(2245,623982233212039317316098850878),(24,430845148529579950832810983486),(546,5172522062684853671458984869060672),(1850,374857393693879928483817280769273989312220539307869087025053780687596454399736465582520000541)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 40471672254438633 160792582597837754 207658320871362262 234264058605012006) (.w4 224271709801222330 235670153590937390 217372618040740150 83001456577287426)) (.seq (.w4 320397681891541917 261983618594833506 117026788645866290 210899430936254498) (.w4 52006378436761966 102252264294917150 322789729571509146 499124592516662))) (.seq (.seq (.w4 270013137183376446 217377643100703994 48349853656482802 213292914246092290) (.w4 52426482004336930 104784834952764414 143731736900082186 36809843264398386)) (.seq (.w4 100846753634127682 272544779885284578 49471278048811078 228637157510026010) (.w4 252132810476684910 304070329555821162 42433719867118850 168675256594669110)))) (.seq (.seq (.seq (.w4 70375187218446 40463267038561418 229057072006365518 182609990011390834) (.w4 102253849222649154 88321997497769562 43563640729044422 234542600002667618)) (.seq (.w4 281553662767860642 182050467594049570 172053089245793074 57920453910534062) (.w4 35537691135777118 214563760897983954 189228534846265706 137440106884009219))) (.seq (.seq (.w4 492583394812818 253684238380893282 49471278112907258 228493821421753114) (.w4 309982012585345170 35542888240579934 228916072765527770 228637329323136998)) (.seq (.w4 116886025373550902 49897214407937278 78748098788493623 200487065704890515) (.seq (.w4 104786217648331034 306885203789289498 296466665499205186 281827153488709718) (.w4 217375409761097874 277611594576925954 355943310624958 288027054578014674)))))) (.seq (.seq (.seq (.seq (.w4 103090543277441170 208368901974990666 207242452131190818 217089476487349850) (.w4 320916815739553162 290843707217611682 199361144308962882 116885574356902162)) (.seq (.w4 213009300532038910 217089321909294850 317474364018328970 179371447235580693) (.w4 78186136791615770 281833458509611318 317439763689317230 217091250185897706))) (.seq (.seq (.w4 49897214407940574 191870069450151682 134337650011213134 326306564946862238) (.w4 279860689746463602 78743786561545298 207939654293198438 33011567559378018)) (.seq (.w4 132935347638435938 218642012697725778 120545333165889470 62278084547912074) (.w4 117026788804073486 143347765574968126 259846546908714242 273250374224907122)))) (.seq (.seq (.seq (.w4 52144401262386706 11612378240583554 104786217676248074 218644005566614778) (.w4 134372791396800446 327153949032257297 253679428085421846 208649835582525162)) (.seq (.w4 216667109285241914 302101744092908898 117026788645867498 213009300376066082) (.w4 317435937061672194 57211389162595387 132933200136315846 101970943999282082))) (.seq (.seq (.w4 48349651765630886 325429134132579134 216954691696264582 207664488583862182) (.w4 297736866501199634 101970085082634122 201613969340336958 5143547812321734)) (.seq (.w4 14566967866496178 39055376924348862 143349758343972058 218642188795448550) (.seq (.w4 207661254342285246 493777371989090 32862214291260330 18648711492075654) (.w4 201471871447138322 189224772231042818 233841420922946211 271416440469914274))))))) (.seq (.seq (.seq (.seq (.seq (.w4 351845906448550 32863197852663822 288027011600941994 189228186764648522) (.w4 101262098392091474 317440077521029294 290877521309010230 201755068788317945)) (.seq (.w4 213009386529038582 213289607268603650 278986720869942882 217234470299702882) (.w4 322226221271288758 63686099605980102 317440077521029950 207237474422953218))) (.seq (.seq (.w4 285915063731063094 117026788645867498 327541278906587170 199361144393501602) (.w4 326302957029630226 224835355558086234 101965833133171518 317474364018333606)) (.seq (.w4 4581044487002009 33151983080513374 493966370603978 38211389877452818) (.w4 213012822311633974 35115478869546242 199220401398192386 108159253039749506)))) (.seq (.seq (.seq (.w4 170084568345678574 109145248772983830 109848957690252322 110411924824198198) (.w4 111115633741335622 111537859091828186 112382305497451626 113086018709818494)) (.seq (.w4 113648985843633298 114352694760901794 115197145461492918 115619370811986838) (.w4 235388906138045950 50035989000817302 176565163033300070 105489643295411386))) (.seq (.seq (.w4 121813435351375446 59610205540519278 92255100857293018 50315161828526450) (.w4 110836280542434278 101972627625940950 107878581312623334 107315614178675702)) (.seq (.w4 228209103790608958 207239493002136542 117032741468572714 57211311783352390) (.seq (.w4 112662891504273130 217372617936014686 43842925426185474 112705231309051954) (.w4 273241883071677557 230606206767923202 217375611611585434 215822413917787394)))))) (.seq (.seq (.seq (.seq (.w4 101123031717412911 120967588772913494 67625954495762238 179232629588690302) (.w4 234539073809617930 213009300532038562 49898026164098818 62282113234046302)) (.seq (.w4 215119783035213558 74387060820517694 50603753582303678 171920499316168754) (.w4 137433969368045330 494984281531474 105483952471087070 288027011600941994))) (.seq (.seq (.w4 207241726389193978 49898026164101794 215686512416984414 310255841688258870) (.w4 218637163771792290 189231240602261494 317471121335715210 116042433839437761)) (.seq (.w4 189228186779716858 137439243595588259 495263454401870 3449075671308238) (.seq (.w4 132929201572224042 213294155658372190 101262519148552466 213852088930476706) (.w4 215264536351938630 116892171590768998 101965833133168674 317474364018333606))))) (.seq (.seq (.seq (.w4 195801081149333321 297032626197171534 213009300423513682 297309887816732002) (.w4 314304400170489090 211741954475365954 219341907745505550 208368188954581470)) (.seq (.w4 189228186966360110 200489744726459786 232994131237476634 189228186672240418) (.w4 59746781341455939 217511297987714810 201753690250875814 208363795175773762))) (.seq (.seq (.w4 82971383258087470 279756717108304350 221592277234555161 145318365369532686) (.w4 119419407693455586 266205073136484726 32440250916865326 235946414260420614)) (.seq (.w4 253680329960915874 279718955763048442 63689831849596510 100845520919009038) (.seq (.w4 219342487352052986 1625003101198082 200521511320232766 286057253696504849) (.w4 254947504259506115 156154941384759142 282537270515142258 53055318))))))))
def a16 : List (Nat × Nat) := [(1942,2676361681621847841531601886074625903603171360),(589,9298059828743069237310),(954,56998045288911288130285910305032181481230569487190073599544112323977625698320),(555,4868332963676597119367116323684382),(1196,2525818316905734847170889685683333332049320666248434376750),(2216,60453375179036238461534255),(2255,76169706117030787599024158),(11,436875004458704901),(1424,5111662454473025866744664452218927),(2032,20771479586612396935972157499279409183),(404,2372797205514198612033106002449687072854075658667298837742227045552815638450885938390118522791605655316730829721302516145917241348520365095561330702)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 8656362756710257 33567009853603950 492600547279210 125049083107672066) (.w4 247917325907861010 100842192223541250 219342491798932306 120407447694415802)) (.seq (.w4 5560202429402466 286049235189173082 217369100265789682 106612909376902402) (.w4 139691550195748739 95352622865650650 286054333165275706 48350021033858858))) (.seq (.seq (.w4 251292903640865010 102113365103550262 116047278408409918 189228186779716858) (.w4 272687148545705354 161215911750467586 48349999686032954 170370736599958502)) (.seq (.w4 322646818938887078 67204648268793646 213008578954462590 213290831253146454) (.w4 9506225238640226 217376418974828723 78322148689679618 302095550735523778)))) (.seq (.seq (.seq (.w4 49895010996128994 213857470516237666 217369100343646278 317440098891011330) (.w4 59888635557879747 325739418777748870 280003677718776690 39476867933340798)) (.seq (.w4 286056687057046454 302099875715028322 272541717574257890 219345876129744266) (.w4 1625003101198082 218641462945981246 217621220292630462 270011642560319438))) (.seq (.seq (.w4 16119263635767630 211605718149175406 9501436250229102 48344398897415558) (.w4 219345876244176018 213857286036461314 189228186779716858 158014958717048762)) (.seq (.w4 201469371933072821 100844546044008038 63690037915096322 95214397920289019) (.seq (.w4 216249642965599614 95247769765218638 41870796757079225 106195078586369086) (.w4 49753758146693914 95214312070776190 217372617934570718 218642012675577766)))))) (.seq (.seq (.seq (.seq (.w4 48346524912523022 16121152318047206 105484403472145778 279014125994182022) (.w4 296893610916121990 95212078609401442 56928604174882698 102111548343649630)) (.seq (.w4 218642210260850778 297028412840023998 217369100254515594 43989215121872130) (.w4 329543694769791846 104783881457961618 217369100355967066 265189434811684098))) (.seq (.seq (.w4 54256893970815262 220044538411164678 189228053736135826 170932767466035270) (.w4 53976690370614654 51441216370451402 60167116712248734 171919357009009598)) (.seq (.w4 217378115481045406 120547996198964050 63690038007764582 300937843453266870) (.seq (.w4 267613869671648646 201893916489221994 219908795993359778 138284484454323582) (.w4 213009300374618210 318137094612385838 14569459025647706 119560591697843814))))) (.seq (.seq (.seq (.w4 116889010485534122 118859331026357502 33002956081929906 63690038013534202) (.w4 192604074151316406 49893971800823362 126562407458872898 54538291491309394)) (.seq (.w4 60167116712248734 86629170595568574 316877204849759842 95215067895631706) (.w4 276482444559453926 33006160097772442 63688534849821738 213858767730710286))) (.seq (.seq (.w4 213709925646407750 272544779886071034 189228053621704074 200518268610487102) (.w4 282501636222031857 33567009853604778 295486622466637838 48349960935902002)) (.seq (.w4 324892494057608547 232011627470455906 48350021132818262 158019996552992838) (.seq (.w4 262551494798938113 193305218783446686 138140607367944558 3870545121320818) (.w4 232005768891793770 192600418897952782 100846650576543250 219342491798932306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 228631724179265474 35117201151427934 56928604147747674 189228186779588966) (.w4 213716402417500318 237214417484812683 218073942957170354 217370388794248118)) (.seq (.w4 158019541466813698 39906158222054809 157422034092367058 12037279484022722) (.w4 43004362938720114 214703377285366 495727273115666 37929919230581974))) (.seq (.seq (.w4 100846650553605274 228634743738146370 117029894047991134 212305621510458274) (.w4 213857595078279438 213294297288349626 228494336940115554 200482074927894922)) (.seq (.w4 82974436779300598 52005648252837395 271413773191810686 43564409646022658) (.w4 270852515671770210 228493821421361550 35115740754153866 272544779885939618)))) (.seq (.seq (.seq (.w4 219345150262581158 228770262855784378 200487100038977606 317436521176827274) (.w4 246221779980685707 101832122027017906 228495938929629634 24558951761906514)) (.seq (.w4 240312476180348938 117030203067531278 50737795316127778 158688597395999586) (.w4 201747827379216562 103800406899363874 119275466152020834 276480726675164486))) (.seq (.seq (.w4 8514796484366050 19774851928359834 492592248856098 32865422645723138) (.w4 288027011894018986 218642214611653002 228635031502390622 213709925646407618)) (.seq (.w4 317436521188497142 116886033977772850 272543920986066174 208054880611009930) (.seq (.w4 259349781452758218 296893898679324693 234260768644077158 46943574078725166) (.w4 104786226510108898 101970943999413498 207242800104806310 63690050799343550)))))) (.seq (.seq (.seq (.seq (.w4 65939375780240586 54538291645580798 102810270741499622 225820925836592818) (.w4 201609095781488906 201753338079674806 33006160306044942 253828850135662690)) (.seq (.w4 259311912717059858 224271512232597438 224413117264894438 101970811042079170) (.w4 272543920830089526 208230681264031115 189228186960992062 179794908483914658))) (.seq (.seq (.w4 91130446526485474 91555502245743110 124908341488847182 217372622307657910) (.w4 120548674803927918 233805919831661118 189228186872652494 191198261410761634)) (.seq (.w4 90292412552907054 183738170589252442 105489402614719562 298014026212642270) (.seq (.w4 213150068085164574 120548816436926854 183700530651013410 78466915846917046) (.w4 209775838690091586 229901192158841506 82973856896322466 305195871796040962))))) (.seq (.seq (.seq (.w4 216666881603737150 230466667608872978 82973857083755170 95814202937117490) (.w4 25692827267832841 209353656100527382 117026788645872282 35117201124038690)) (.seq (.w4 49752800361354815 230466152212796398 120548872356956518 95778357012796990) (.w4 95810243015152898 217797261443668209 224553803332002010 217372128198072566))) (.seq (.seq (.w4 216914577824224514 165270916178191382 5841660385104534 353280620825478) (.w4 37931998161868402 270012377035375590 105485541515139578 181204917400181350)) (.seq (.w4 97321555972524530 49752211892275794 253405516706154358 213012513267849790) (.seq (.w4 104786217732737874 189228058024151858 47083379565300387 208229152181131478) (.w4 237671217332292442 0 0 0))))))))
def a17 : List (Nat × Nat) := [(992,154147450966377974392930497),(404,2535581008154376416561883297079310),(556,2843641773102133860696521958815172808482742288),(2110,631415314056778833748374462480),(676,12656108461894115831609979824732364307690644274648097508098079),(1469,900815593589440558),(1368,343027723728313742239081792919552664182815),(1842,67707225244629192795349023),(354,1135017068937609278),(589,596748761531839483779469811803),(1342,41875570467743151747004121488129351786),(647,495232236594637932382782734353),(1423,596748761531839483778194743387),(2309,7527172408113588576286),(680,41875570482596921061104584019031867422),(1688,69662832652862254695464028453652962027159117835884564990907665019691860205584)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 185145820328958561 224834526613542954 253686338792006298 32862214273827010) (.w4 288020264204173874 189229870344374946 102248179905501795 217374705357756434)) (.seq (.w4 253682542052579242 32862214273827010 288341704129454074 207940723657611049) (.w4 288307146760460070 139265201689399614 95352622882818918 50034228045226338))) (.seq (.seq (.w4 176982779759756670 102956106417772306 493124736718762 32862214310658986) (.w4 236377719283064826 253682541950738298 58064188064109826 185287514654086402)) (.seq (.w4 217373300840798226 5840814308920246 189230342774915082 192883848270483319) (.w4 272542396164539862 139300703919475638 216808684406773773 139268908315907054)))) (.seq (.seq (.seq (.w4 105489763553839922 352021968395306 298437522965201830 244781927786026242) (.w4 50036976799124362 233986049620904782 298441057584748782 229901192158845538)) (.seq (.w4 35817899328605110 95780650506977290 237676208297411978 89589421014717329) (.w4 62279355887060894 201753329259185558 239327777650313090 237641749713986582))) (.seq (.seq (.w4 272541069161597878 49898455627274154 105485867987143331 217375431182721614) (.w4 189228663690041258 57215344675166819 100847505116568162 78462762732427178)) (.seq (.w4 233000019751147546 58064192450696450 237638979344996490 236515974446122462) (.seq (.w4 49897214294694366 275215278910900899 205697269123975526 228777104728201578) (.w4 298442874439014974 104784834757990754 102255099225350735 182050471812600678)))))) (.seq (.seq (.seq (.seq (.w4 298021061246394642 213150003555801610 229338714727324006 95779555308935122) (.w4 305163489847350530 214001137222491602 297880474145332566 197393473776977498)) (.seq (.w4 88314657358549422 2886645435008934 33006160097776666 295909999136021546) (.w4 298441057668629982 214561995543743842 100841333344770406 272544779885154282))) (.seq (.seq (.w4 189223075858156398 245517349662919331 16958873994203126 10493779925730326) (.w4 166712718467864350 77197297886370846 57922824500873082 234542707481319830)) (.seq (.w4 116182337931774882 229897919389833250 224829613145133554 325039618322532534) (.seq (.w4 6825946598908419 225955242293141514 306323933292200870 224838056919635774) (.w4 218638830104811554 105485855235547651 38210432350883498 271976319381209094))))) (.seq (.seq (.seq (.w4 189228186680500262 263392483937124543 4577088881760070 33151983080513374) (.w4 493966370603978 38211389877452818 189228186779583542 35115478880032838)) (.seq (.w4 46374120473331894 102250829982794702 218082713439243086 43849393698048950) (.w4 234546040371746626 298442874299286502 256609292717722418 105489282566527386))) (.seq (.seq (.w4 208645248655758894 295910235203371198 213153559785048246 298437518616107078) (.w4 48350484910642434 225961275654374374 233139889609837494 13863808919083934)) (.seq (.w4 633320845279242 271976315119928346 116885561432940582 213150068085165310) (.seq (.w4 256600049816901702 291405209832331674 229897919393762230 202002374141740502) (.w4 284080138738142590 50033687081453438 291402357841007394 78039360549094870))))))) (.seq (.seq (.seq (.seq (.seq (.w4 216809783963621782 120407937315569854 234542222123540770 54118334113808575) (.w4 183739274347091970 102246096884540390 295907216021070542 224553803103275190)) (.seq (.w4 213153559785046206 104784834942015878 57215344748429503 213150003507437846) (.w4 99998436328184198 282537644015033614 102252238623939014 272124242448154754))) (.seq (.seq (.w4 36944632253718386 81982647202940170 351863048701514 38211389923460478) (.w4 67205966884832310 264523675200200394 116886265896048642 105911464969181218)) (.seq (.w4 120545333334972486 104785345958189578 48349102118871330 230606978567734246) (.w4 135741322681195098 270011427712732658 272544779886071034 229901359636354986)))) (.seq (.seq (.seq (.w4 227051997910601058 98586720119103102 217232945398743050 305195696721036314) (.w4 217372171117600314 217193239718204674 101828776295861902 218072847968700050)) (.seq (.w4 178808317058816278 251293943133706742 205977893681695570 35115478778061090) (.w4 97463620590569758 176978901348058650 121811519743007350 176556706065488790))) (.seq (.seq (.w4 229900461909540994 306323460615771906 272932418875624098 214838896362330390) (.w4 57495771801650622 217372622124030554 298442904403253318 121809883226118058)) (.seq (.w4 50034236778548594 189224750701155226 272538350404049286 237390481138459138) (.seq (.w4 237357483120859149 176556706065488790 207239630456815746 104787377290942174) (.w4 49894362632495394 6691316599428354 306324251137346466 6725989698964130)))))) (.seq (.seq (.seq (.seq (.w4 102247698953869125 185287519889986662 48344532241162250 105911464811239458) (.w4 105491855214581830 5840814308923670 70512656187402 32721472488539038)) (.seq (.w4 237044359474782202 62708079645105790 221033832641137498 233985744582680794) (.w4 229901192158841650 4722447636701474 211220079509506 221069184685900706))) (.seq (.seq (.w4 147744953037825097 78044072158368337 232155113701705314 54965572246900102) (.w4 50033686854175006 217374438966108406 298437518616106922 147710722288194818)) (.seq (.w4 225955242420800438 33002956089789378 67345823850074799 131415899915619990) (.seq (.w4 78048105203046429 131385530191518198 220470410255868230 39484109074010214) (.w4 493829103093086 253680330028554518 120550766260723706 217376066879163742))))) (.seq (.seq (.seq (.w4 49897944445820482 95778533156132098 189225236241350847 320673487795558539) (.w4 189223166016687914 137430159564115607 127025369578150810 290559535044565502)) (.seq (.w4 244112319812013506 182050471807754518 35120748644081938 217372617832733194) (.w4 120407593618315178 295907542195701086 100845387858910206 50034235679282434))) (.seq (.seq (.w4 229057248231235918 40184747103030130 282672493091953090 39478199071473674) (.w4 33003943992432918 228494057859259434 252140317911752922 218635892383881574)) (.seq (.w4 217372128198069186 95812819827890090 279962253804117297 106757646481691170) (.seq (.w4 175014469402300526 277188885013530982 37928763883585614 105485305260613114) (.w4 104786076017692650 175049464817454434 0 0))))))))
def a18 : List (Nat × Nat) := [(989,23021338306822919391799133777364515321189363089438),(1688,4868318107186941539689768732598302),(2176,5111672360109661594122840495882270),(2250,188589250564003691573267919926045238962177264087973916),(98,37221933647843397506230523543643463697),(2070,21468236358589051939071307286401455195781015019582),(1463,539803821697912479409610260619),(32,2810213793674379030992026369969626665881960478),(1686,279064775490002542608031208137646582267934),(1049,70729724513352067728007325),(1195,253692937270098410843066802051318757729429623604379678),(680,9298059786405697536030),(47,4612122917621102518277),(1243,103678890804095250017713532902964167493385405640686655814024527877)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 6691419623724853 131067128072706082 47081253460711982 155303988092147514) (.w4 300268888258844482 67486535597496978 236373952649037198 229901381133473590)) (.seq (.w4 209354682870596582 104784834866512062 297310218453686831 282533679901514190) (.w4 5560468694704946 209775624018794306 277189915908836186 34129852654752230))) (.seq (.seq (.w4 2744795519452462 493330723308570 38211389877452818 100841629736043574) (.w4 102953039810334698 104786076113898326 217369254970721254 235807137264243970)) (.seq (.w4 291440471262431906 189228186936612681 315604361155874447 34272711593623554) (.w4 164174199598154714 102956106402830146 104782176255547306 315645657271179070)))) (.seq (.seq (.seq (.w4 300270705046394477 39486497162463402 262133079171990918 58480427267982806) (.w4 49471286657877446 291402357841003918 120550766474106950 117024293168027454)) (.seq (.w4 189228058075535394 49898455540242522 121532985766284194 311529901792101766) (.w4 224694433328727934 230886496155404474 313638881045842746 9221524857495230))) (.seq (.seq (.w4 224834990545903106 213153559800125998 49898455540241666 82685345876380578) (.w4 295804042244595022 78604904546373677 317017547132831506 2463960504147654)) (.seq (.w4 295479514295762954 116042433667079674 207242967630813218 189231064501522930) (.seq (.w4 223703674674389199 97322707177247822 49752211896732242 208223057771438470) (.w4 211194322689734 128424016865722382 295769042611279926 143350643297682654)))))) (.seq (.seq (.seq (.seq (.w4 102113365208403170 213009386443053146 295514612961449218 270011698474982525) (.w4 161643639051330586 101269334441956610 297451617552211891 325182679380068114)) (.seq (.w4 161646022876930658 104786076163446818 295519865689675686 204286569662060841) (.w4 35117570358846258 188523447155598131 297033368268018946 290702956914612002))) (.seq (.seq (.w4 34552266762952390 89580796489826382 353499517356750 67203308229690750) (.w4 216251223500463818 217372592098839478 207241726385130322 272541820806437862)) (.seq (.w4 182159418994658210 270430341848697790 307588826843781402 306884452316021014) (.seq (.w4 253405318992569446 50034236635941586 116042433876005786 189228053725255714) (.w4 251290464130635522 104787377396850486 99998436439198550 231732896918210738))))) (.seq (.seq (.seq (.w4 229903004629274966 125053970843503522 120404703237574122 100277962324381026) (.w4 207242551078749574 33144720079525798 641962471394250 352971354080318)) (.seq (.w4 497501189506102 218638907489453114 48349102036028666 59149382321382426) (.w4 129551909718398322 102250237072711930 55107370462940106 51300470291761954))) (.seq (.seq (.w4 49752228995072014 277325280276579386 105489346985926138 101971004273790202) (.w4 207239149482869734 105911464929466278 325182679231174726 161187682179946530)) (.seq (.w4 127437810849617482 116890724173939770 213150068085165310 275462339426326438) (.seq (.w4 100313876804732042 161219837444953673 225957097719137242 327851868419720406) (.w4 244816084480232838 176556706065483686 218637163747155294 295482035718005786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 102956106417767398 229897610157954986 189228053624325514 277156317520926466) (.w4 188517868008702022 49752211865149162 236375915542939510 213153559799205866)) (.seq (.w4 224834462163212198 201750413158290671 17382314713226902 230608165048228890) (.w4 329543694692064154 224689343908615514 188525083548131250 213012513240324342))) (.seq (.seq (.w4 117026788635384366 49894581566773282 217622538750072922 9225415959847578) (.w4 224834526444593770 189228186778930402 104500843131871439 103941938909484630)) (.seq (.w4 236369696180608254 253682542032525130 6826895644491778 277183486191009958) (.w4 288020277089468498 120548292461400042 293341790063370530 80717521752623790)))) (.seq (.seq (.seq (.w4 179517970213832958 102956686315293030 298437522911074218 238306225161307606) (.w4 67203669073794670 101825082796217878 230460018912203554 209074728042963698)) (.seq (.w4 213156604871903486 277190225092614534 288020277089468498 120548292461400042) (.w4 275460831892807970 218637163691705442 102957790008773570 277183731020405802))) (.seq (.seq (.w4 288020277089468498 189228186778800106 157274295911221419 6832401859025302) (.w4 288020272794371066 201998281070810370 67492295279840638 89721675733468550)) (.seq (.w4 213156802555876262 189229294870534534 96724578099858782 278595680142298554) (.seq (.w4 157276881392568650 78607593157364438 52567923949505494 298442496341776626) (.w4 272541223819349346 49898455649553262 352052263062454 492669514220454)))))) (.seq (.seq (.seq (.seq (.w4 143348328375845802 95777635611774178 47084311573209295 124067000275638486) (.w4 269586612634061722 49470882945894994 63691567109703046 224833070698534686)) (.seq (.w4 229901320914406650 189228053763001270 150806580813731586 280000422195563274) (.w4 216390045349123670 219345150405450786 150839081977318226 48350222856822421))) (.seq (.seq (.w4 184761455236686354 327854136072543021 207241726385129234 184724809613282658) (.w4 295482310459860070 17804539999362758 105482762555031634 288027011628467110)) (.seq (.w4 116042433787271726 213150068136548386 95778554708559242 264377955465468463) (.seq (.w4 282820441884923842 351845871059110 33003943924531214 288019422604106302) (.w4 6694636591057846 35545675726913798 213153559799205866 189228530546052450))))) (.seq (.seq (.seq (.w4 128432082995028175 218079736887711318 214554303244602294 285486070440074758) (.w4 231310521059187106 189228186778800106 2501288234391642 228487482036912809)) (.seq (.w4 245904309991315854 92961515704879798 67203669160297854 24003810125488946) (.w4 39759764468867142 45388649608578006 270006028903711418 123922577652910634))) (.seq (.seq (.w4 213150068085164850 105911967402762530 2469436622838334 228777804818613222) (.w4 235812638960192162 92536365417792243 255792401772517014 94514399801578154)) (.seq (.w4 100419039142283886 49471157990655498 176983479890150798 236371195140314010) (.seq (.w4 120407426269776834 104786729022590306 213992955428411746 295485342599020614) (.w4 26571397233973606 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1243,2810213797662205039785282274588155217397375007),(931,60452047013462931373547548),(2101,596758130854628057330268627084),(2028,508960086287327237),(2310,2810172959790348518376410765012231254069215263),(1879,2810213794505288549796107113335093349910577183),(712,10668864398327048874588863155519504),(1339,5111763967672568712287374099095583),(2253,20463309021273454975997713944755613206461926817823),(575,596757828660066644569105768464),(554,34065524351806951001956925790552064031),(1117,623982233212106868559583068191),(637,4422072909465583438064415082160218),(1071,32155723579617805120839203921441424751019312799760),(1312,500946159639734769439314494748721833951248),(2329,70729724513352067727990929),(1675,9298059839184470278206),(2099,495234050610417041242409132061),(17,33234594550593265610702276286501609489),(170,427427887447283965697742213007969117093919),(188,5111763967671904467338146406203454)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 26565723517687041 121394706097838529 54259604124146014 67344397905364418) (.w4 212310569556576118 243551208003666602 34129852654752230 24560076879364482)) (.seq (.w4 38069501338124302 216251390788043838 116885561521408334 219345880425633826) (.w4 229616410067804450 35114078705878486 189224476094175594 214555776522585482))) (.seq (.seq (.w4 24038122567434994 158823623574362409 34693180421121042 39479925648327414) (.w4 214842431066806550 176556706066799898 214560973274415786 35114078705877746)) (.seq (.w4 189228186779716514 228631728676997998 95778842570332522 99678137022350730) (.w4 203438863596852806 66079117761514270 168115549244032382 85503275033498446)))) (.seq (.seq (.seq (.w4 58900213030913554 264100779630986886 84659687529059410 213150003556850238) (.w4 120550311265897822 264134855903353214 48350222856822421 213999410750232646)) (.seq (.w4 2885661862731462 253680330028548110 295485342591033338 95779057256438118) (.w4 189228186778800106 95808567859682882 234683019706570977 178811022708771754))) (.seq (.seq (.w4 95352622657504534 7249507511238678 35402133537620154 189228186768315634) (.w4 235666257862265734 224409603920306042 78463063337108463 82228273303721898)) (.seq (.w4 78607593293022614 46937415011605030 102255206398238730 171215184060420154) (.seq (.w4 32862214274746550 225955242325778426 116044430976945078 319973871901019366) (.w4 120550938267290478 189230858337198370 224407448027076838 151610540677996098)))))) (.seq (.seq (.seq (.seq (.w4 156155675987870422 353572468097410 125049083107411334 216250716694322890) (.w4 217372128224283574 207239630354844526 43849032866137866 104785345924628638)) (.seq (.w4 5600089954656546 106756224867703501 170928185796529678 306885366932511138) (.w4 201471871580706586 171214320742376550 213153559788721886 120548674701304710))) (.seq (.seq (.w4 224415054344429858 211326618101421826 234864001073357274 224125882779116449) (.w4 238344152929601722 147710142462497538 234828241097655514 224266268071495434)) (.seq (.w4 319973695717185398 224415230448705846 102955977549095362 49934941374449034) (.seq (.w4 105490549574408233 252526041558357250 25684757232420134 216952913733688598) (.w4 116886025377218750 209348098610236670 189228049425046626 61292720277068811))))) (.seq (.seq (.seq (.w4 55243662604831014 25691362849132362 116182337864008494 189223153065990178) (.w4 95814022574311166 74523023454315681 122234234736417846 217659156663698154)) (.seq (.w4 185140477513632418 35537738578073622 212871784304809790 32862214273827010) (.w4 288020264204173874 255690606766005258 26250649167665589 261145052016878322))) (.seq (.seq (.w4 255650517355266310 32580739291742402 35543923396772774 215680396520531054) (.w4 49897214407940450 209208529433044079 28078003147970742 216812502555361590)) (.seq (.w4 103801892790671342 229201013549372674 69181067811660207 143032181109889058) (.seq (.w4 216671730690493274 84272346014223710 84233497992304449 2754394940580270) (.w4 105490987452399626 87615083351872770 2789579365089358 215545865363065353))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189224720876111258 148417119688631179 37928763876903822 253928374131564026) (.w4 87330199393212634 179230709737523538 269443688930548598 104081984934975274)) (.seq (.w4 83810246128371082 120404703234035174 37928763883588514 306883868040568314) (.w4 90430413167369794 49901208755441786 247384539332158574 209067460994731713))) (.seq (.seq (.w4 116890479361464338 83988186581243938 101825628202017021 62987660520392070) (.w4 217372128326649298 125192487813194018 6829442645170970 105490987452399626)) (.seq (.w4 130118380535256322 81704887371110522 206401570549338062 217094248064818666) (.seq (.w4 190073011064480002 104787377487154426 352971182512650 38210247447610422) (.w4 270006020313514346 105485309663712514 216807138241058075 2751929506141466))))) (.seq (.seq (.seq (.w4 328130976763284406 46373201057909666 104782627226590710 209209293945476339) (.w4 217378308593489138 50456930095008654 298440838691362258 176556706065487106)) (.seq (.w4 104789074016927822 281551737722478146 50456930331068762 229198213463872978) (.w4 189230660825716770 2749769105999742 209743301202873250 50460147056578682))) (.seq (.seq (.w4 189228186767401866 127022280466598818 106335103205578598 253263636696865174) (.w4 208371813881022062 270007631126534158 298435366825823482 67484697479156994)) (.seq (.w4 176556706074658246 306888107172626510 90468278740524610 272649762921453617) (.seq (.w4 286190917387091970 39484796236792950 235952758230812270 298435366761600738) (.w4 306879165171573870 198657473877057090 29314873179579274 36665369154356042)))))) (.seq (.seq (.seq (.seq (.w4 215828667440108502 230463927354067262 104081147306513934 77336836904519050) (.w4 2749769106000534 303369425358621602 215543992654537611 83924497691255690)) (.seq (.w4 83990870962017522 10213305543364121 213852089128125906 116889122168838214) (.w4 35121161083885602 37928763883591438 329120378422861291 218642214407835458))) (.seq (.seq (.w4 279018695749864830 189230660822827974 40744668963084046 217905040170090506) (.w4 286164543245845446 174163133893512042 121527132777554890 62984331984569438)) (.seq (.w4 218637163518035410 189230660774468086 39378513073474366 119701702854908565) (.seq (.w4 218637163723295566 33996618412658046 43559453287979414 329122839485290550) (.w4 298442161464084818 49470298969675010 52004162015007654 104779143996835214))))) (.seq (.seq (.seq (.w4 207661254579790958 132932949739283338 209066576245097822 101260706824263698) (.w4 217372618017678218 209602563714520322 56931434342322126 87618159814318014)) (.seq (.w4 209494544101087638 1619350873904970 303369656987490234 189228186779585442) (.w4 303404854284721730 222864158693593341 153094197338899246 49752976395148425))) (.seq (.seq (.w4 300264232480217530 211181272248426342 216668483626280018 35541870306596834) (.w4 298437522793895970 32580730938002358 32862214273827010 236375606223249402)) (.seq (.w4 157136526347112703 216812502722611118 104082006358300654 105492761350833546) (.seq (.w4 33002956054404138 153092977824571386 328975427426652905 49759131251316754) (.w4 262443888624076274 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1876,23021338346299661882066173414696248932974675632144),(557,579417902955044648206113800331),(354,138551887396926),(2331,623983442396113346226348105792),(1340,37782879903088131147276293),(2338,507615869519213562673314086958),(2155,5111662454473026064918443434139712),(1087,343044672906638809941280259028913429676062),(1864,15047249557712429913825392352832670056058751450591371915830652461855784976)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 199497058582858321 299703601793535918 196545788908082258 153055108896983398) (.w4 120409238705609278 105492761516510562 153092977824570410 124908354366019345)) (.seq (.w4 216668483840713810 116888138575976418 49894616004106274 253682542102515038) (.w4 5840814378257762 303368445831086090 209741381189440770 303366994302278414))) (.seq (.seq (.w4 94647843412349182 226099158209464338 152460347310151886 152525586637456482) (.w4 124908362960803601 152495693668885586 28078003080989518 116886029682672346)) (.seq (.w4 105491399830870050 352052069080106 125930642557698982 137439041698340669) (.w4 218637163518043266 272545282490832782 33002956089793578 100848308393809678)))) (.seq (.seq (.seq (.w4 282812783867792634 32580730904183794 288020272794370214 76923088985494786) (.w4 217094660381673542 26257439362065542 217376251394727782 120402443950825026)) (.seq (.w4 32580730938002786 288020272794370214 102246096708375810 218637163788275195) (.w4 189229294973297802 125895332553001790 352021968394274 125930642557698982))) (.seq (.seq (.w4 210052932785342737 28647172226094906 48349720572134174 209066576245102662) (.w4 282819183479953426 217373721765680910 328133128491436942 189230811132010490)) (.seq (.w4 317158439225954559 317194108833699074 231446456961011917 51581958299916562) (.seq (.w4 261139953780851434 209493229818151922 236378290483169638 298437522899409266) (.w4 32580730938002358 288020272794370242 49471277225448706 101830670513542746)))))) (.seq (.seq (.seq (.seq (.w4 223427662922187498 9226274997737878 217370135524483690 301146719611852034) (.w4 209637033811445897 222577813191992326 301114236705249082 29203911744880810)) (.seq (.w4 153062019419276074 105482758259802306 288027011628336030 272543920986071470) (.w4 303404854284716942 122378219180072213 217372248601992846 236375597710906626))) (.seq (.seq (.w4 102251434359884134 357931843387558 288027011628338102 52431700379110806) (.w4 229018813650246654 102246221352209946 634304645896482 116883641608372234)) (.seq (.w4 189228186932944450 272644686284265542 286190917387091970 102247423916180598) (.seq (.w4 32307493726789210 52009917305523562 49474615243769230 57923090998037954) (.w4 104786217755941214 217377643124820878 189223153182245874 214555776518133830))))) (.seq (.seq (.seq (.w4 174589950476979559 185147138906068158 45388048305950958 328834144616775690) (.w4 48347010452757546 252132810377861074 49894616004103418 217377643124821342)) (.seq (.w4 225500376478323970 179510874946341770 207520010003087362 32863198014544446) (.w4 288026242998406070 6685900716449282 228915806232710550 120550766537021414))) (.seq (.seq (.w4 49897214407943278 126735635182298223 190492526370293778 50737550395514610) (.w4 190525296907720462 22869844009615481 288026504821932982 254955531565996286)) (.seq (.w4 212449043330172974 53980469791757606 64952345966085622 50315715866723854) (.seq (.w4 236656952354870630 62986672527049518 143348272321856454 120402443950820582) (.w4 281552206943030626 207663938854263042 81841337600678246 191621033256486966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 49894615849698666 120550311201020310 73819158813710582 48775441960077078) (.w4 493571456961842 6548985730237354 236516021666775042 236653305967217082)) (.seq (.w4 270286627909605626 213710745825641270 124207170960037978 224835119326107906) (.w4 272543920986072174 188666597453825418 295906935658092578 189230660665808910))) (.seq (.seq (.w4 29343777087201091 104083612821554230 326871980102820439 146438883589425022) (.w4 105484077017797530 298442436149322326 102956106386184766 188665760800905606)) (.seq (.w4 13871233621136642 188658923336704514 272543920881211914 139224881709909386) (.w4 185286540758289346 17804539971305638 33003943894646794 217369371008113706)))) (.seq (.seq (.seq (.w4 10530141066695938 312373239915417573 102673832468355534 300688167196368186) (.w4 90288143307310974 101825108322485630 180219879479251858 188943297398121546)) (.seq (.w4 237639060987910718 316731055660015894 272541344021677030 213150067929189262) (.w4 295906962438166918 216816114722611490 209040021653621554 209356679973506934))) (.seq (.seq (.w4 96196170603668590 81001457684258506 272544260306179538 101267127646096270) (.w4 316730037567690658 196578284769056002 29344425814331649 104076281067799366)) (.seq (.w4 493493917090639 273248729305260982 29765989559901690 196547154744116574) (.seq (.w4 217372128206460146 102950995394761986 10488033144546414 137577720827192106) (.w4 318988159550685914 321946516063197294 105907431953733654 229897829093939234)))))) (.seq (.seq (.seq (.seq (.w4 189223157462272830 306359675990743387 306322387038836761 185143286234683738) (.w4 38632648864891442 70740270842362 32583947632705546 288027011628467110)) (.seq (.w4 316730037716981202 213148448776984610 316774915846116610 233000423181981737) (.w4 309974599495656178 310015277260669118 178807857420900153 97603507890886466))) (.seq (.seq (.w4 176556714639166106 105912173547951106 213148448776986178 189230660684159366) (.w4 209349395585506278 175052265153176170 187541879544287509 176138217390933374)) (.seq (.w4 58619386625069626 209213069105104278 102952640297108258 120404037500868522) (.seq (.w4 209354682870599010 202839695195964886 41447776619397710 75090242744817790) (.w4 140249251602040902 161219777315804998 36952234326819378 351863048306702))))) (.seq (.seq (.seq (.w4 37929919230444602 116886033977774058 219346391527790626 297309419675517926) (.w4 189223342142724502 12775124793497406 49757975773910637 49478734129864586)) (.seq (.w4 176560580223632782 230458026127854518 131098574627870530 78042135059175222) (.w4 309980706978603298 49894615964394282 316770676804884394 32583835963169409))) (.seq (.seq (.w4 105484081377911006 228495307450422514 35545233328382170 316736694931235106) (.w4 104082006324611890 189231567008499082 298296278660719403 183734309417064450)) (.seq (.w4 102249597190216646 35254906481352982 229901192158841762 189224630715752666) (.seq (.w4 234120035288383643 231310504116426826 67486797521683098 62981553028143346) (.w4 39195598907706202 360878355715098 33003943992426510 171154474))))))))
def a21 : List (Nat × Nat) := [(1083,940910596795719714577003798557),(2331,9298059828743069507648),(2000,61964827741088332543934480),(211,87066969304916214821219639169261092894),(2250,9298059818845384482880),(38,2286098640814405112241045380851125693301637149),(1305,5145504064325473222512331142074202468163701959365222264735748076689539711766852878341)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 217791428757233657 116041136710951130 213150102444903654 189228414581938414) (.w4 121532985717791110 244820134567549170 230459696891895494 217792790207070290)) (.seq (.w4 313638881000357902 116042433670749706 9227413077563426 105488247274801530) (.w4 224831816501239298 288549641648150442 123641107023209622 49475049249639854))) (.seq (.seq (.w4 218642583981067762 236513079438156102 224689004405000694 492591949356742) (.w4 288024069575869350 180215889380706682 183741039630819194 120404600205416838)) (.seq (.w4 316736578966984942 100848424218728362 189228186778800106 221847480856546190) (.w4 211601315763392462 10908673645151034 323915930361469142 116047278490196338)))) (.seq (.seq (.seq (.w4 213012822311767290 62282920827622658 323914232830990358 258607727167474586) (.w4 301958223399945598 101266960144735378 216948584261952298 189228053623676482)) (.seq (.w4 316771226473532322 61046631536330437 61016274676160541 61575621208773602) (.w4 125189820606776702 266353146598066038 213009364869519262 301994460185695490))) (.seq (.seq (.w4 62283814218041025 217200605582138946 28646651484278714 119845446986963826) (.w4 97468443941211478 67486320815835798 103803112678819214 49894616004105474)) (.seq (.w4 301995134414818654 231308575662481229 215405338242258974 89581273243522018) (.seq (.w4 61575621125668878 49751859662751102 270006922373172714 212732842102038418) (.w4 117026788653206454 213009365007931426 120407245660034306 105908157824568674)))))) (.seq (.seq (.seq (.seq (.w4 328139120144488818 244960733744956810 253407011208367438 50034236629386970) (.w4 236377826793165722 189228053623675250 316733392106621858 217061607388554350)) (.seq (.w4 61016274851273746 125328784273376978 212732163479899622 213009970442737666) (.w4 125224854801683714 257202963435690257 57211689786083602 120545333313869734))) (.seq (.seq (.w4 216669712169868647 178815060137025334 97462387931028638 82122156344674966) (.w4 176978918513772414 272543920900215706 120410935050701710 132932915493575654)) (.seq (.w4 217372617935496254 132971755934913794 101128619295049149 168401272028601942) (.seq (.w4 132935605301216606 59744655331757422 179234699762140566 217372128162154218) (.w4 120406696069893006 125189142209438226 328139120205564806 216634236718876042))))) (.seq (.seq (.seq (.w4 103094267017502954 189228186767396326 49901453633194914 213291762191671686) (.w4 217378098307733282 213009300376062862 134374891896374874 215828353748115521)) (.seq (.w4 103094309966911538 52151088734997870 67203827930040110 179234699762140566) (.w4 217370796727014378 207239149303305474 49901453633195358 217056212979753350))) (.seq (.seq (.w4 125192569541304254 116886025413140870 301993240424418558 51300470266729889) (.w4 321094098000219034 36671176012793726 212733782483207098 106757882675134466)) (.seq (.w4 175572510027613566 101266960155222274 116888808713429382 101965832976275490) (.seq (.w4 104784834969671590 214247308579248650 159110274013139658 49899757002359598) (.w4 105908157803469798 213294688231523671 232011167699769694 67626981024795262))))))) (.seq (.seq (.seq (.seq (.seq (.w4 212304036680901814 10914145574917094 231030326069627738 217376109819666250) (.w4 104785560560012174 252132956405042526 228635263407039598 52431206441195943)) (.seq (.w4 231027117910460134 252138187868542210 52431206560471463 48352847234801938) (.w4 252132956507936722 234548690380986342 328135954787273634 277051367922963714))) (.seq (.seq (.w4 223709171992565922 196122519789964042 62284191991269658 116183171262388246) (.w4 189228053623674914 189331937187927810 81699982608372474 49471741911959250)) (.seq (.w4 60307837206594974 124912258379618578 327152626253895262 213009300382877418) (.w4 207241726423010230 273143494035446130 103233496839167437 150520279292909734)))) (.seq (.seq (.seq (.w4 81839706348389594 232150153014479138 253407011328428118 220471432541183054) (.w4 319122686585143606 215405338306092874 216391102007942738 100845404908227938)) (.seq (.w4 213009300426528802 5841355474799542 70512656187402 32721472488539038) (.w4 158300814543233018 116047278584694957 189228186779716858 195841452935383215))) (.seq (.seq (.w4 178388423711857270 106751689260601962 213014506012608786 62280017348859650) (.w4 60307557894654246 49471827816810026 208329269050541730 256500637689126674)) (.seq (.w4 105630612678314810 143344209519780950 253544360054033234 207801502352739186) (.seq (.w4 201752552011664862 217372617793152082 105484270185160258 38070484885117994) (.w4 288020277089469578 120545333313869058 222014030103483267 73677095382358470)))))) (.seq (.seq (.seq (.seq (.w4 239189814744778818 60307557877750694 175571526569104150 106193163126376210) (.w4 271557177854597134 218637163716609122 175717327861258802 143347456376637614)) (.seq (.w4 272544779885939942 105492761285036942 493828933229610 71672271143850) (.w4 189231219185877918 143483413476574399 55241725561607350 150525553666362230))) (.seq (.seq (.w4 28078002976523482 207801038518950238 327150770756461750 14147237883615598) (.w4 100847458017682286 101967486644194554 33002956054402982 32862214273827514)) (.seq (.w4 57213463561445370 105486426425859070 228635263407037482 62137201169964875) (.seq (.w4 253682542100944834 281869699450475778 191896439480195021 327575590363138462) (.w4 62137201197520814 252695365208318226 214560973274423970 252138410954530634))))) (.seq (.seq (.seq (.w4 40885544102729702 253680330028548110 49899757121118202 316770676804884390) (.w4 150246612610255129 189227907700562134 98874224291583746 208649672580604998)) (.seq (.w4 300305829389210882 186267592750469713 188104713483257886 214141844757350674) (.w4 297035542490456318 120410084660025350 213009300543049902 211572793949623554))) (.seq (.seq (.w4 49750992120255714 207660107826136658 302099661128275902 117026788645870046) (.w4 297208913118435362 208364241858528849 213713443232225046 104784834866511918)) (.seq (.w4 212021316170582195 214138855428790206 63692778286160154 300272500302485262) (.seq (.w4 1625003132783522 189228186765825782 213294030097454850 229195584865767614) (.w4 137433061990569218 95245300176193298 0 0))))))))
def a22 : List (Nat × Nat) := [(2331,1135017067729920064),(433,8397467279626915539668747034910750),(1881,40926818776480607126616099374753366910925022519360),(1940,40047151762223692659091519362872901662),(555,4868332963676597119376462977966110),(1248,343044506854568721748666287024343989354526),(2250,76169706117046182976421918),(2133,18270922747191457436151079203890321323498171449375),(1067,32155723579617805019409823835237538130290054258704),(676,10160219959537248396505704847161944225796511533946108412064475621121196063)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 302102469875272337 117026788645870046 40891982238783522 189230342775046158) (.w4 211185146296967563 103092261143381806 39478091742913542 213289418351641950)) (.seq (.w4 306884460841473826 40890564904946514 36948175601598478 105491537203494922) (.w4 120549976156740650 225818537986655351 106752436679548530 100559428734224482))) (.seq (.seq (.w4 171912682466642214 201467224333423526 207660107704505958 150246488078877814) (.w4 105489948035318810 300272221292921766 213009365007931138 189228186672243822)) (.seq (.w4 206814621781132074 300300138639067990 150279666782247177 265228346096687365) (.w4 59327330412989830 213009300424818958 9541942122714370 7961570143049881)))) (.seq (.seq (.seq (.w4 161363650071822358 9501518014520566 214560973428557150 54115387546472622) (.w4 230184518110087030 228493855926191714 28930717382678466 213709925486232382)) (.seq (.w4 316732833746720502 272544779885939506 213009300376062862 226632207698044014) (.w4 47082924186206766 182898375741344646 281126352280028134 26389488141804526))) (.seq (.seq (.w4 237775989002933138 278454650607836110 92960081076881906 49470762671737154) (.w4 277325271714039174 116885716262132370 104083690045377790 213153426642109834)) (.seq (.w4 120407245841437954 316739731562630498 34272685977274243 36665201650632126) (.seq (.w4 217372128337403470 211431223247706634 102246118456104382 214837105477230158) (.w4 52010084838477170 82263112850802598 216666898819909006 327853478994187162)))))) (.seq (.seq (.seq (.seq (.w4 237641921364689026 117026419203315422 213007711288629282 207242967608530858) (.w4 316739731562630498 133073747575932802 171913962378829266 168258563151562414)) (.seq (.w4 216666899028313438 38070618231218706 147713999323070546 105482762555031554) (.w4 253680329960915870 120543722729447418 143348147911992342 104083690045377762))) (.seq (.seq (.w4 316736222577231242 83819152661386498 57215344832353126 67631340563924446) (.w4 213007711288625970 189231219116156014 64814812653717379 49754479625439098)) (.seq (.w4 68756372804800050 91693491121365934 28781677717952674 105914471467915306) (.seq (.w4 213150068081101710 189226486056688006 325458377671483607 309701555660982034) (.w4 217373983810197982 229900462010342978 135746686166996738 49472446298917362))))) (.seq (.seq (.seq (.w4 277325271887316358 105912173607855130 189228058020088718 295763510611220870) (.w4 49901453633193858 161215018550725107 225957097719137242 105630041318823990)) (.seq (.w4 67204253307571986 48352039637288334 325179367930796102 116885681714961758) (.w4 102952649062681854 229901381111191466 67633389140776706 264552816607437610))) (.seq (.seq (.w4 17804540223100033 105482762860036178 264524899250668458 116042433848609266) (.w4 328130976842586146 89616659737021294 54122242308774641 190771763603244422)) (.seq (.w4 83811968255333054 52568035569503682 104083689936852930 102959486646551946) (.seq (.w4 89586388688770986 2429803954510198 9788301592167398 9822214598760878) (.w4 65233958371660605 300548731097515406 152215043341092774 189228057937123330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 300655105813974366 68895147481828734 49470754065417730 223143932959331226) (.w4 228488190691973070 229620189624601486 303049541433755094 213148680863812298)) (.seq (.w4 329685307359462870 303085154252295074 68193860989420894 89586388521654210) (.w4 49901105541744514 316770676804884390 103096547720632561 264771448567044130))) (.seq (.seq (.w4 67203827930040110 120406395390723454 175677471494309466 296465419841117778) (.w4 49894615926511874 233983056069469294 122240486977413930 52851434637429070)) (.seq (.w4 213013329062201066 228775648708076654 97187590552527658 224974233306334818) (.w4 29212076391602222 189228186672235306 101974255519599502 201044380645893167)))) (.seq (.seq (.seq (.w4 224693269537429550 225256103441670066 224835119174984750 217379064679441194) (.w4 211292169229899010 144054124534499510 224415032943907590 179480712397790786)) (.seq (.w4 229198213407116214 287181689260542874 217372141236453630 213294512205794658) (.w4 8978386681271554 102246053858187125 217372248612872450 208791097193075970))) (.seq (.seq (.w4 263003454288238350 98587411739777573 251855295463754702 95352622813094826) (.w4 49470754080361018 104083952000766874 29209868664245598 224266392631711534)) (.seq (.w4 283515943216023994 45391518870342582 262976786673106954 28506490391961354) (.seq (.w4 171349414847521890 272548160199531050 53415444263834882 242847774028400778) (.w4 90003215310591578 50315702994143070 274229347627107710 105491399815530826)))))) (.seq (.seq (.seq (.seq (.w4 208086714002512938 224128129064829182 213288546478654270 28506490579653890) (.w4 171349414847521890 28966752228548162 259311912717063037 49471278239783142)) (.seq (.w4 230458519851179622 29210178015532974 104081147527496490 272544994808628618) (.w4 72243518109061894 265929894553916350 202313869851952534 304768978975268730))) (.seq (.seq (.w4 208792059091553206 229901192115981666 102959237436741862 279577273537208630) (.w4 272543921067595638 49759164501828034 126598681579034626 73823656865761034)) (.seq (.w4 28781677718347530 304916897772803958 327710383602473350 235668603168428806) (.seq (.w4 104085386638203114 272579105409533322 223705461200328341 283380110614398342) (.w4 45675811158169354 104501457297805914 32581774577436270 218078852093122334))))) (.seq (.seq (.seq (.w4 217655183731786966 232999396908662786 104788623043666506 331789425547222986) (.w4 48634236430254382 116044920554199062 189228186779716858 295027075022528066)) (.seq (.w4 135605515984637266 104500245922515158 152631315996018286 236377109443578546) (.w4 73566565764022 309139980190819766 216671765280792522 120407554973048646))) (.seq (.seq (.w4 189227667257625954 272541356999902566 330529149235144119 48631380169531986) (.w4 276056594177892391 284509815917449734 26107888857064750 339676329890358486)) (.seq (.w4 100848626255994694 105207047331581178 127692924533146982 40744544661871322) (.seq (.w4 351863048700030 213851114230064350 37929919230842950 116890724113129106) (.w4 256481314 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1067,129363954952750138811097228),(2101,4138106793497782782545327041273887),(1523,36225519842484884463925162375205347359),(2153,7564007339569039155339),(1217,109957605752862),(1936,16913072192),(1423,9298077857435230150686),(2057,623982232510981968373914279966),(1956,23021148660642222583077522321488475106455671234607)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 25263863168966289 282222252742607846 236371195390397786 16397122398233859) (.w4 162069390665914438 13164356128672174 104788623081671606 120404131873101858)) (.seq (.w4 103795381749489954 130368233892020942 352593198125266 253689409521779062) (.w4 100839237497069562 272539630297879810 286365928967667839 209209452767286425))) (.seq (.seq (.w4 209489351591924214 71792792508434 270006028938444810 116041840965917466) (.w4 189230660684027938 37689620167723838 331789425824569381 105209589846841154)) (.seq (.w4 280531637786190114 165720409250141846 295063508317965650 120544890959366502) (.w4 255796043916418803 165721585865267666 303922617065871630 162349671559794026)))) (.seq (.seq (.seq (.w4 302234080537420370 217093956010837614 120545333323303730 272539630297882914) (.w4 94508090371671926 30303020600334254 232434359469408898 241721212784151386)) (.seq (.w4 294215415338700714 216807700740645262 218636188832699102 217516297535693246) (.w4 92817960646545918 67203802164824494 176982779689371022 104780131908912174))) (.seq (.seq (.w4 120404131873098546 48630576996884770 289567517676871234 209212966024550439) (.w4 124909853416950670 298435611606063138 189224630632912814 209072211449652155)) (.seq (.w4 242424152772385474 274369243316167610 353443650143534 105489948236912450) (.seq (.w4 288027011905553318 189228186674862118 272539630297877858 278695547950533438) (.w4 87189706652848638 275213668206446382 84659000331539438 236934759522700214)))))) (.seq (.seq (.seq (.seq (.w4 330531562988705782 215539787995218662 120404131978477694 189227667257625954) (.w4 4477252404315494 13167690087735237 209072211448635026 189228186695966818)) (.seq (.w4 276030301684172134 284501942959539134 10626477375167938 117026788732510382) (.w4 48628012891052066 294388713080032114 5700914258842201 43562189021184002))) (.seq (.seq (.w4 302237632548249082 331795245389912190 52011485075019710 35115152412837262) (.w4 116885561520757258 48628012891052066 210901459325750078 209072211449644079)) (.seq (.w4 217377952119596210 272539630297879810 215794656607538034 207526328100398294) (.seq (.w4 105209590019457150 278732122634362919 275109189041591194 268037770042482009) (.w4 36804109483057898 16405690709901330 236510850475825086 87189706717994634))))) (.seq (.seq (.seq (.w4 49471278054180654 217797772306751094 104788623043658730 120404131978480894) (.w4 272544998830317858 189228427304568274 295057654186673667 104927011045319938)) (.seq (.w4 25127695582042690 104219655730695046 281692935573414178 124206608259554882) (.w4 276201029744890467 49476097019681698 57921849593758430 165584301663131566))) (.seq (.seq (.w4 32865422609285314 100840062089763882 10631794534717474 124202433602722030) (.w4 189230390206863618 103939473680139779 36805213289651650 176560554411754894)) (.seq (.w4 120404119109567466 141377671517277538 49760406702850838 189504155532723130) (.seq (.w4 32583281912643586 35263530677109670 283525482307325426 105485971006097606) (.w4 270014468551416390 31596732257734394 57913495955112306 307025477607298990))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198370991131531198 207523862808696974 124202433399294834 233982948495793990) (.w4 116885561692854510 105209589952220414 200348922264227166 97184635826705666)) (.seq (.w4 149540794873356118 49334891333228342 103794668800247006 200348922249025570) (.w4 48630577079981994 104787377382696234 295906961443750886 281554822588078098))) (.seq (.seq (.w4 298436921619977942 48633639298209342 205731340905555242 236370671202014697) (.w4 181067809132578190 105489364114807590 205695581217693754 105204453062812970)) (.seq (.w4 289573887205646626 205731340852860162 105491361169740709 104222490440309310) (.w4 244572345250946626 274798559661197213 34240994429310978 202596658968462630)))) (.seq (.seq (.seq (.w4 327432421747264334 244541563143788506 43846344297352670 117026389129372362) (.w4 120544869361457186 48631307141325090 189227830237404738 35121161005244454)) (.seq (.w4 169802956104699359 17945539541147838 84653618832412738 73587862738998) (.w4 308858273257168354 10635805780549578 116886029682674482 105204453171334398))) (.seq (.seq (.w4 48631307050623266 234544798976641854 216815131175191271 272541223660487398) (.w4 289573157061206306 274655604921833174 102247694606736934 121534034837051190)) (.seq (.w4 77762322255645626 3731070365140902 181059957775728774 492583356932314) (.seq (.w4 32581727232399378 288027011905553322 116885561614732766 200348922249025570) (.w4 189230390187461486 208332945560241510 334748967414080726 205690985508706678)))))) (.seq (.seq (.seq (.seq (.w4 272543920986064230 320922936260365230 224970333481540218 101832607593728910) (.w4 32862214274748234 313360249396202422 10634710742401738 213153203417979386)) (.seq (.w4 100844524570484774 117026788645997794 200383316426299426 6721698986402993) (.w4 44686203496501421 7817886349331738 8516003209485134 209206287262747274))) (.seq (.seq (.w4 83817414490915894 9925109036813238 27664023985264730 35122599917066170) (.w4 209353394322610094 217377368155553982 162067723230745858 93100517955012398)) (.seq (.w4 176982869884208510 84661998334841754 120404131970751038 213290861483593058) (.seq (.w4 281692484901214018 200340018879731694 332111062932463170 116892618253600337) (.w4 6691608638325018 200345589459787330 150519381840405727 25263712759385818))))) (.seq (.seq (.seq (.w4 7811164774273018 15552250532921510 235946418555388254 288027011868197798) (.w4 219339678492068658 27661550045037926 213852350066956218 290421941389825846)) (.seq (.w4 215548059992266570 200340018693999866 215580422574251586 143348190818016965) (.w4 147955180024958178 91551271820528218 209633889886737526 169801332377454370))) (.seq (.seq (.w4 84661998280315494 102108258386909758 104785449122338906 35118897655252438) (.w4 200340018693997926 215545238202162754 225961152204152463 270013210208308150)) (.seq (.w4 39196436563958686 70379494376506 271131890189926414 275218538856390202) (.seq (.w4 116885561520751590 6691724412652798 102956106562737726 275253117635205034) (.w4 209492933385458785 104222490597591398 6381342755758 0))))))))
def a24 : List (Nat × Nat) := [(1956,5111511405233985292151113411682351),(2368,404098994027594337822222831021500708664979880668127292),(2034,19037602887352354840588),(1980,3040840846863902825181435229775039428118339372457795879051),(2033,316950433158366403387520843818),(1954,24910163632698163992735839156325709534640234075344957856645259),(1536,190836675041327270995103051298090822779478260424212540),(1423,1135017067729920030),(47,4612122903327451357189),(2063,430845148455666861102344822815),(1531,9298059828743069737057),(1139,42014895034990977003806737),(1955,76169706126070426540712027),(1485,76673488637887070963781214485650954389030883752066385453782527579795113607184)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 298437522706208565 209770830659786558 33002956054404806 217369254883823594) (.w4 94647620044821762 238622432442910566 50742287745225834 105348742590437838)) (.seq (.w4 240313455704481902 218642583766770354 209770830758611906 492583359422150) (.w4 290272076933041078 143349530966694954 9925203526094050 6691419738670438))) (.seq (.seq (.w4 213153559944959550 209740432035354606 209350160205943206 217370534682236910) (.w4 272544260095284482 103935217328101359 236374090063486634 311107435799318310)) (.seq (.w4 119563259041356066 18655639409332678 15411744972800106 351850163929434) (.w4 32863202141732878 19774886475400106 276901010689433594 124208034259214566)))) (.seq (.seq (.seq (.w4 116185670758242234 217372622138969322 298437522901238042 105491064998795510) (.w4 200346392625356290 121535996517782786 224689004487708438 2887525904621254)) (.seq (.w4 499227717731710 270577384272237478 217372592098839458 9925109025803154) (.w4 270289565673791778 272544999092722246 213716380996277822 121535996413842690))) (.seq (.seq (.w4 172337201328099606 217792867571140802 6834227266394354 32862218563682386) (.w4 213150042381157290 217372592098842554 105489609010515298 292389354221936130)) (.seq (.w4 215545577555957998 49194424584151159 210895128668215438 27658707043424010) (.seq (.w4 272538449171519522 215546316223092826 236477312218631026 229620211110190318) (.w4 224555585561499906 189228186857314286 215688797475477055 207911033665296418)))))) (.seq (.seq (.seq (.seq (.w4 49470552226076126 167413927577850458 5841660433733898 317292678234970510) (.w4 270013274548536378 116885561521411998 234545138428480338 272546742778921958)) (.seq (.w4 30718309578119202 31596307152175638 211125582628098 36663238885179394) (.w4 18824410110823314 208511494770726677 217372128280511106 30787809586910466))) (.seq (.seq (.w4 59043956995196481 61999031998030018 244112998249338738 36383829850525454) (.w4 231729692695793906 105210448989462186 120545333166151590 57217457713256970)) (.seq (.w4 236374386462889998 61716229827532578 85781223746373006 176978901375847022) (.seq (.w4 43848044850383778 246365704476853099 18788474238600066 25268153941689378) (.w4 222862462317138231 280562985577028386 211182225731031150 244118985532311266))))) (.seq (.seq (.seq (.w4 152632995337932558 13159893723189558 48625629048807058 35121161019919710) (.w4 67489739754112602 50034988223892054 208369064979403674 215545238202163014)) (.seq (.w4 264341127125081666 30760824408054158 77059162957612926 217377647335905854) (.w4 215545238186301350 214943681756601922 18795401830404810 119000622528398490))) (.seq (.seq (.w4 25268561994649610 67204768559729278 270009915894862486 278456737877531550) (.w4 353005514851278 499317865512966 16678511243363354 231306913566760474)) (.seq (.w4 77060339933059662 217372622138968882 200346315201776558 120545333166150914) (.seq (.w4 215547132113000970 242387491985890882 100842578720526086 56331759300711682) (.w4 125049083211875754 135609574656640654 101123546991102874 213015365069637054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 200341560690148710 93099435600321086 56511489657734874 275356115210012030) (.w4 56544483726138946 59466569028409125 135609501527900674 264242032519745006)) (.seq (.w4 177542066101227306 93945157808626106 60027233962231514 176560580109731198) (.w4 43848130738457526 105204440107516674 120402405397564242 104786728777354594))) (.seq (.seq (.w4 57210126368050010 236374386462889998 60068040370231074 77715326179093) (.w4 61440411284082846 176134476455942586 199919653243526938 213294688231563510)) (.seq (.w4 57217002469925690 216671928374597490 77056895178703162 213009300532038910) (.w4 120402405375415870 104787377485450594 493741995951078 48628012967335578)))) (.seq (.seq (.seq (.w4 13167688093112390 16402589670383250 634485032656839 292106814180887478) (.w4 280141688081291530 213294688298010262 11054337700864826 57210289569729370)) (.seq (.w4 218645818042161122 104786217676245134 213009300532038906 215540947503617598) (.w4 13164020073209410 219199486542254703 306886814483912791 49471278250007102))) (.seq (.seq (.w4 219204984001732198 166009550717524366 281693283657647706 215545963947169826) (.w4 151505330019048490 288020272794370214 281727041992723282 222724022501052745)) (.seq (.w4 231870430295823510 67205017668361898 189228186830964094 231903875189120578) (.seq (.w4 30052330795500057 151645371741307646 43706066188698710 116323079717847758) (.w4 283523987672209442 67175619715206070 230184535453926782 104646975099314326)))))) (.seq (.seq (.seq (.seq (.w4 101126562128009346 287603644007125306 158971100076645930 57210130775480750) (.w4 151512502792165346 36943768952832530 633406780932794 33143693540392962)) (.seq (.w4 253680329960915870 100844988220776442 217372622138183658 200346315201776558) (.w4 77097276496090370 24281625699750353 24419330805531522 70375187218950))) (.seq (.seq (.w4 36663238885179926 25265546807151866 52430656549585955 189228053728797286) (.w4 52428881621912382 227045310414522086 53557067745793142 241303600037695618)) (.seq (.w4 272544779917008626 101266397641775014 93944247126920542 227046727920585342) (.seq (.w4 211464967700552806 292949778617271946 120263841239078438 135608019668109102) (.w4 213014506032405054 120410131939661058 93099508614761826 176556706088421082))))) (.seq (.seq (.seq (.w4 176978901375847022 327534187925930518 217089321969714642 104500778429516398) (.w4 217370186902078474 101262106981239726 43840554436598282 310264196281074038)) (.seq (.w4 200342926449380258 187219925637602882 57216289505480546 227221282860205743) (.w4 55944103086325766 87053203971837650 87189758235713306 101967521003931298))) (.seq (.seq (.w4 104787377330001830 189227667032966118 14989957730437551 156465386008548758) (.w4 61468972874407253 87191102547893305 55241338978764450 83110033242396834)) (.seq (.w4 220043546283410838 52430656549884758 216956044759205466 101262106981239726) (.seq (.w4 235946800832381646 310264196281082242 272544260181002382 327540531503633666) (.w4 327603434700735954 0 0 0))))))))
def a25 : List (Nat × Nat) := [(1423,138551888150625),(1531,7527172397666147246145),(1446,309519165554840916847443181600),(2033,5111511405234243546568145345404975),(1179,94905289007687715818692634),(1557,945824578020984762216302895109),(1647,1038061625827224585633616704167314516678190097647942901802869981667374),(547,623982232584850009462045155358),(264,480499972275900954697988049508771565928453),(133,539804728798218159339634565150),(129,125131755146224476835897374),(903,343037860126335525227333876946978730147870),(427,1366751695731903083027656433694),(1111,28913305329117643550699498474043686953),(436,10912491029794559381704666292273182),(2144,2810171598660536031184321448842987550714085400),(2327,2609492117454465342754724659026298274924707856)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 101266397653574749 265223454250280031 211465289730301454 49470887466833946) (.w4 301816931979298190 105486628120494394 213009399367671442 189224750985841470)) (.seq (.w4 127197619082037390 61441807239682953 49752211861473602 213297007584675502) (.seq (.w4 217659981165299154 189228053621708822 297877386252165631 91416503266546946) (.w4 165302869583927326 234545658125163082 353267534726118 189224772423189558)))) (.seq (.seq (.w4 232152446506140631 206394767398606054 352022117942230 37929356585927698) (.seq (.w4 83817672159854594 67207628966529974 57498288658391286 233842550378796974) (.w4 306178084754626586 217372617829060126 272539630309673902 104788528368654858))) (.seq (.w4 200342926449382658 634485032652319 292106814180887478 195276982603423066) (.seq (.w4 57498288688667814 212731167055222702 203586120702558522 127162992976011206) (.w4 104786217676251762 101967521003932922 48630576996882342 168507427334331970))))) (.seq (.seq (.seq (.w4 95074682621331670 306181048292280770 52431915079637078 216953420625675866) (.w4 215718595940915234 159814090469613409 130394011159167742 62137201079948838)) (.seq (.w4 43704056248869138 189228186767393486 18650936379376998 46661059458039826) (.seq (.w4 200340817549001402 317583098571759170 101266397732607902 285809326975394627) (.w4 236371195282788525 213294688287660058 18657409001396726 46659101122956642)))) (.seq (.seq (.w4 105482758282608806 310264582966150054 272544779870996622 200346315201776558) (.seq (.w4 105490986415133954 50313667421340730 11195689159040538 208226047080203866) (.w4 213012822311639062 234542222123538346 211714108985843 305190366838987226))) (.seq (.w4 217372600663483002 116355489662833922 222864257429741669 207980598094534422) (.seq (.w4 116320043358689385 25268725122015714 213148410223728674 237465674333885698) (.w4 62001209629024738 80152432779922266 174727101601352590 57218883769930806)))))) (.seq (.seq (.seq (.seq (.w4 213009266019082458 104784834862582638 141626129050573322 178816838149800710) (.w4 95352622664188962 50036586005076422 103794668797370026 105487856448508826)) (.seq (.w4 270009915894864382 249599312366862394 34270864800292586 351931803173026) (.seq (.w4 236368626725224454 271131890189796378 331936425354008602 295907181631045950) (.w4 100843343288671206 117026788645867498 213009300427577378 213155243363604030)))) (.seq (.seq (.w4 234542222123534478 105909522411389926 85085705378663350 104498356091291030) (.seq (.w4 62136174772160174 213009399167131922 213155243363604030 101965914516425634) (.w4 264067803970475266 104222735253441462 25265469434039214 200346435648166390))) (.seq (.w4 202559611866256642 212268063202902 272264945512153102 43840799435457894) (.seq (.w4 54255939435731014 67350415154548090 210199610085023990 202600236732717510) (.w4 45388967455294382 37929919195709458 104785564853802918 211461196596579134))))) (.seq (.seq (.seq (.w4 43842908264399162 216956087729587174 116888598036810578 297879211484452898) (.w4 50033837295961143 246505905054357626 270013210186946838 102246122642015286)) (.seq (.w4 104219342293637642 303085317284889822 101262227319363606 116885681714957138) (.seq (.w4 200346315309255934 77062092124001538 324191654193302435 223676947952900006) (.w4 254104058696901346 234126705450093966 231310169115793886 208230569402639578)))) (.seq (.seq (.w4 217372622138183658 213150067928009646 221700301047006686 324758860717172070) (.seq (.w4 151653622442959006 79729296897148358 327431017302789006 43702561568268510) (.w4 105207906216510158 105489252295579558 52887885886326238 217660655712147933))) (.seq (.w4 305160414780528414 104082620406504830 52853281557258050 116042433667073626) (.seq (.w4 213150068081104930 141479580419167490 336862443573674626 116886029708104854) (.w4 32862214297557026 604535062662 0 0)))))))
def a26 : List (Nat × Nat) := [(2175,554663031584191748765194338334),(1511,554663031621085238012931088414),(1532,34896853085975122116854633607705729888237522239514),(132,461464764283572548998510963712217051283482),(2256,4543767367086238933368651754455070),(2030,37783101264016466308882437),(547,76169706126080322145361950),(1666,309519165554827406048561160224),(744,76169706126053382231384094),(2303,38884340947133306626031813161749930014),(749,212289272679168200985731608754482574344075141717911685029188321306),(140,386148466635283246419698873314650688087609277946265630)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27fe4ff49fe13fb27f44fe49fc13f727ea4fd09f993f227e24fc09f793ee27da4fb09f593ea27d04f9c9f313e527c84f8c9f113e127c04f7c9ef13dd27b82a105400a5c14b6296441a06ed0cb015f42af05380a3e143023d83f807320e241c40387070c0c08153029f028a03a005780930032006000b0014 else 0x288c5114a22144328845104a20143f287c50f4a1e143b287450e4a1c1437286c50d4a1a1433286450c4a18142e285a50b0a15942a284e5094a12142328445084a10141f283c5074a0e141b28345064a0b941528285048a089410281e5038a06940c28165028a049408280e5018a02940428065008a009400) else (if page < 3 then 0x29265248a489490291e5238a46948c29145224a439486290a5210a419482290251f4a3e147b28f451e4a3c147728ec51d4a3a147328e251bca37146d28d851a8a34946828cc5194a32146328c25180a2f945e28ba5170a2d145928b0515ca2b145528a45144a28144f289c5134a26144b28945124a241447 else (if page < 4 then 0x29be5378a6e94dc29b65368a6c94d729aa5350a6994d229a2533ca6714cd2998532ca6514c929905318a6294c429865300a5f94be297a52f0a5d94ba297252e0a5b14b5296852cca5914b1296052bca5714ad295652a8a5494a8294e5298a5294a429465284a50149f293c5274a4d94992930525ca4b1494 else 0x2a7254dca9b15352a6854cca9895302a5e54b8a96952c2a5454a4a9215232a445484a90151f2a385464a8b15142a265440a87950e2a1a5430a8595092a10541ca8315052a08540ca8014ff29fa53eca7d14f929ee53d8a7a94f429e653c8a7894ee29da53b0a7594e929d0539ca7314e529c8538ca7114e1))) else (if page < 7 then (if page < 6 then 0x2b1a5630ac5958a2b125620ac395852b065608ac0157f2af655e4abc15752ae855c8ab895702ade55b8ab6956c2ad2559cab315642ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a925520aa295442a865508aa095402a7e54f4a9e153b else 0x2bca5790af195e22bc25778aee95dc2bb65768aec95d82bae5758aea15d32b9e5734ae615ca2b90571cae315c42b845704ae015bf2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5a56b0ad595a92b50569cad315a42b465688ad0959e2b38566cacb95962b2a564cac91591) else (if page < 8 then 0x2c6058bcb17162d2c5858acb1516292c50589cb1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265844b08160e2c1a5830b0596082c0e5818b0296042c065808b0095fe2bfa57f0afd95fa2bf257e0afb95f52be457c4af815ef2bdc57b4af615eb2bd457a4af415e6 else (if page < 9 then 0x2cfc59f4b3e16782cee59d8b3a96742ce659c8b3896702cde59b8b36966b2cd459a4b3416672cca5980b2f165d2cb8596cb2d16592cb05958b2a96542ca65948b2896502c9c5934b26164b2c945924b2416462c8a5910b2196422c825900b1f963d2c7858ecb1d16392c7058dcb1b16352c6858ccb191631 else 0x2da65b48b6896cf2d9c5b30b6596ca2d925b20b6396c62d865b08b6016bd2d765ae4b5c16b72d685ac4b5816af2d5c5ab4b5616ab2d525aa0b5396a62d4a5a90b5196a22d425a80b4f169d2d385a6cb4d16992d305a54b4a16932d225a40b47968d2d185a2cb4516882d0e5a18b4296832d045a04b40167f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2e3e5c78b8e971c2e365c64b8c17172e2a5c50b8997122e225c40b87970d2e185c2cb8517092e105c1cb8317052e065c08b8096fe2dfa5bf0b7d96fa2df25be0b7b16f52de85bc8b7896f02dde5bb4b7616eb2dd45ba4b7416e72dca5b90b7196e22dc25b80b6f96de2dba5b6cb6d16d92dae5b58b6a96d4 else 0x2ee05dbcbb7176d2ed45d9cbb297642ec65d88bb097602ebc5d74bad975a2eb25d60bab97552ea85d4cba917512ea05d3cba7174d2e965d28ba497482e8e5d14ba217432e845d00b9f973e2e7a5cf0b9d17392e705cdcb9b17352e685cccb9917312e5e5cb8b96972c2e565ca4b9417242e465c88b909720) else (if page < 13 then 0x2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd717ad2f585eacbd497a82f4e5e98bd297a32f445e84bd0179f2f3c5e74bce179b2f325e60bcb97952f285e4cbc917912f205e3cbc7178d2f185e28bc497882f0e5e18bc297842f045e00bbf177d2ef85de0bbb97762eea5dd0bb91771 else (if page < 14 then 0x302e6058c09981230226040c07180d3018602cc05180930106018c02980430046000bff97fe2ffa5ff0bfd17f82fee5fd4bf917f12fe05fbcbf717ec2fd65fa8bf397e52fc65f88bef17dc2fb45f60beb97d62fa65f48be897d02f9e5f38be697cc2f965f24be417c72f8c5f14be217c32f845f00bdf97be else 0x30c0617cc2f185d30b8616cc2d185930b0615cc2b185530a8614cc29185130a0613cc27184d3098612cc251849308e6118c22984430866108c209840307c60f4c1e183a307260e0c1b9834306660c8c189830305e60b8c16182b305460a4c141827304c6094c12182330446084c10181d3038606cc0d1819))) else (if page < 17 then (if page < 16 then 0x316662c4c5818af315262a0c5318a431466288c50189f313a6270c4d989a31326260c4b9896312a624cc49188f311c6234c46188b31146224c441887310c6214c42188231026200c3f987e30fa61f0c3d987a30f261e0c3b987430e661c8c38986d30d861acc35186930d0619cc33186530c8618cc311861 else 0x321e6438c86990c32166428c849908320e6418c829903320463fcc7f18fc31f263d4c7998f031de63b8c7518e831ce6398c7198e231c0637cc6f18dd31b66368c6c18d631a86344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5b18b4) else (if page < 18 then 0x32a0653cca7194d3298652cca519493290651cca319453288650cca11941328064fcc9f193d327864ecc9d1939327064dcc9b1935326864ccc989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910 else (if page < 19 then 0x33266648cc89990331e6638cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197632ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c0657ccaf195d32b8656ccad195932b0655ccab195532a8654cca91951 else 0x33b2675cceb19d533a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b4cd619ab335466a4cd419a7334a668ccd119a13340667cccf199d3338666cccd19993330665ccca9994))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f341c6834d061a0b34146824d041a063408680cd011a0033fe67f8cfe99fc33f667e8cfc99f833ec67d4cfa19f333e467c4cf819ef33dc67b4cf619ea33d267a0cf399e633ca6790cf199e233c26780cef99de33ba6770ced99da else 0x34ca698cd311a6134c06978d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f349c6934d261a4b34946924d241a47348c6910d219a4234826900d1f9a3e347a68f0d1d9a3a347068d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2334446884d101a1f) else (if page < 23 then 0x357c6af0d5d1ab935706adcd5b1ab535686accd579aae355a6ab0d559aaa35526aa0d539aa6354a6a90d511aa135406a7cd4e9a9c35366a5cd4b1a9535246a44d481a8e351a6a30d459a8a35126a20d429a8235026a00d3f9a7e34f869e0d3b9a7534e869ccd389a7034dc69b4d359a6a34d269a0d339a66 else (if page < 24 then 0x360c6c14d821b0236006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd769aec35d66ba8d749ae835ce6b98d721ae335c46b84d6f9ade35ba6b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b28d649ac8358e6b14d621ac335846b04d601abf else 0x36ac6d54daa1b5336a46d3cda71b4d36986d2cda51b49368e6d14da21b4336846d04d9f1b3d36786ce8d9c9b38366e6cd8d9a1b3336646cc4d971b2d36546ca4d941b27364c6c94d921b2336426c80d8f9b1e363a6c70d8d1b1936306c5cd8b1b1536286c4cd891b10361e6c38d869b0c36166c28d849b08))) else (if page < 27 then (if page < 26 then 0x37566ea8dd39ba537486e8cdd11ba0373a6e70dcd9b9a37326e60dcb9b9637286e4cdc81b8f371c6e34dc59b8a37126e1cdc31b8537066e04dc01b7f36fa6df0dbd9b7a36f26de0dbb9b7636ea6dd0db99b7136e06dbcdb71b6d36d86dacdb51b6836cc6d94db19b6236c26d80daf9b5e36ba6d70dad9b57 else 0x37e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f50de99bd237a26f40de79bce379a6f30de59bc937906f1cde31bc537886f0cde11bc1377e6ef8dde1bb937706ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac) else (if page < 28 then 0x387670e8e1c1c37386c70d0e199c32386270c0e179c2e385a70b0e159c2a3852709ce131c253848708ce111c20383e7078e0e9c1c38347064e0c1c17382c7054e0a1c1338227040e079c0e381a7030e059c0a38127020e039c06380a7010e019c0238027000dff9bfe37fa6ff0dfd9bf937f06fd4dfa1bf3 else (if page < 29 then 0x39047204e401c7f38fc71f4e3e1c7b38f471e4e3c1c7638e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce309c6038be7178e2e9c5c38b67168e2c9c5838ae7158e2a9c5438a67148e289c50389e7134e261c4b3894711ce231c453888710ce211c41388070fce1f1c3d else 0x399c7334e661cca39927320e639cc6398a7310e619cc1398072fce5f1cbd397872ece5c9cb8396e72d8e5a9cb4396672c4e579cae395a72b0e559caa395272a0e539ca6394a7290e519ca13940727ce4f1c9d3938726ce4d1c99392e7254e499c9239227240e469c8b39147224e441c87390c7214e421c83)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x3a38746ce8d1d193a30745ce8b1d133a247444e881d0f3a1c7434e861d0b3a147424e831d053a08740ce811d0039fe73f8e7e9cfc39f673e8e7c9cf839ee73d8e7a1cf339e473c4e771ced39d673a8e749ce839cc7390e719ce239c27380e6f9cde39b8736ce6d1cd939ae7358e6a9cd339a47344e681ccf else 0x3aca7590eb19d623ac27580eaf1d5d3ab87568eac9d573aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a7510ea19d423a827500e9f9d3e3a7a74f0e9d9d3a3a7274dce9b1d353a6874c8e989d303a5e74b8e969d2c3a5674a8e949d283a4e7490e919d223a40747ce8f1d1d) else (if page < 33 then 0x3b7476e4edc1db73b6c76d0ed99db03b5876aced51da73b4c7694ed21da33b427670ecd9d9a3b327660ecb9d963b28764cec91d913b20763cec71d8d3b18762cec49d883b0c7614ec21d833b027600ebf9d7e3afa75ecebd1d793af075dcebb1d753ae875c4eb81d6f3adc75b4eb59d6a3ad275a0eb39d66 else (if page < 34 then 0x3c0e7818f029e043c067808f009e003bfe77f0efd9dfa3bf277e0efb1df53be877ccef91df03bde77b8ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9ddb3bb47764eec1dd73bac7754eea1dd33ba47744ee81dcf3b9c7734ee61dcb3b947724ee39dc53b88770cee11dc13b8076fcedf1dbc else 0x3cae7958f2a9e543ca47944f281e4f3c9c7930f259e4a3c927920f239e453c88790cf211e403c7e78f8f1e1e3b3c7478d4f1a1e333c6478c4f181e2f3c5c78acf151e293c50789cf131e253c48788cf111e213c3e7878f0e1e1b3c347860f0b9e163c2a7850f091e113c20783cf071e0d3c187828f049e08))) else (if page < 37 then (if page < 36 then 0x3d3c7a74f4e1e9b3d347a64f4c1e973d2a7a4cf491e913d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d067a08f409e803cfe79f8f3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6b3cd2799cf331e653cc8798cf309e603cbe7978f2e9e5c3cb67968f2c9e58 else 0x3df27bdcf7b1ef53de87bccf781eef3dda7bb0f759eea3dd27ba0f739ee43dc67b88f709ee03dbe7b78f6e9edc3db67b64f6b9ed43da67b40f679ece3d9a7b24f641ec63d8a7b10f619ec23d827b00f5f9ebe3d787aecf5c9eb73d6c7ad4f5a1eb23d627ac0f579eae3d5a7ab0f551ea93d4e7a8cf511e9f) else (if page < 38 then 0x449c822940723fa4be687993b72902471490151cda2664be8915142a243d4ff28e4d429a8bb50aa7d84fae1f5a3ea87d4cfa79f4b3e947d24fa41f3e3e767ce4f9c1f363e687cccf971f2b3e527c9cf929f243e407c7cf8e9f1b3e347c64f8b1f153e227c40f871f0c3e0e7c18f809eff3dfc7bf4f7e1efa else (if page < 39 then 0x4c6e9775231a7b94adc970d2aba43b4fae7fdd2e4276a4f089ee9484276c4eb09225418a5bb4ffa8fcd0f9a1793fdc826d3cc240351d49c7114827b446d680a9466a24f442a9be9290258542b87f4d4381fe041a28fd905ca01a4ae08d391f322174dc68cb905a1ff551029b7147aa3ee508090c528425f2 else 0x2054456aa31d158264a43d69ed944c204c4b8896bd423a41f42e68125026a0d0))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<8136 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-8136)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 17, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2513) : wantedMask i=outRhs i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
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
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := outPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := outPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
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
    · by_cases he10_15 : i<960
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
          · by_cases he13_14 : i<896
            · have h := outPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := outPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := outPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := outPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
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
          · by_cases he23_24 : i<1536
            · have h := outPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
            · have h := outPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := outPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := outPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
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
          · by_cases he38_39 : i<2496
            · have h := outPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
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
