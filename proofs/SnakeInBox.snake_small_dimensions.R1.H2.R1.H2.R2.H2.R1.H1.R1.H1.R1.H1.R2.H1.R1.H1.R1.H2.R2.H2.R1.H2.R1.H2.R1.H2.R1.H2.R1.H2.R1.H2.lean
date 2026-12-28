import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
def prevDec (w : Nat) : Nat := (List.range 35).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3a80e9039c0e603940e403680d703540d403480d103400cf03380cc03200c503100bb02c80b102b80ad02b00a7026809502500930248091024008e023408a0224087021807901bc068018c0620184060017c05e017005b0168045010c03d00f003b00b0025006c01a00640180058014 else 0x648191063818d063018b061018105dc16e05b016b05a8166059015f055c14e053414b0514144050c142050414004fc13e04f413b04e813904e013704d813504d013304c012f04b412c04a81270498124047411b0464114043410c042c10a042410804181050410103040410003fc0f5) else (if page < 3 then 0x8c020e082c20a080c202080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f007b81ed07b01eb07a81e907941e4078c1e207841da07641d8075c1d6072c1ca07241c8071c1c607141c4070c1c206fc1bd06c41ac06a01a706981a506901a306881a0065c194 else 0xae82b60ad42b40acc2b20ac42b00abc2ae0ab42ac0aac2aa0aa02a70a982a50a902a30a882a10a8029e0a7429a0a5c2960a502930a3028609e427809dc27109c026f09b826d09a826909a026709902630984260097c25e096c25a0960252093823d08f023b08e823908e023508cc231)) else (if page < 6 then (if page < 5 then 0xde43780da83690da03630d883600d7c35e0d0033e0cf43290c9c3240c583150c503130c183050c103030c083010c002fe0bf42fc0be82f90bd82f40bcc2ef0bb82ea0b9c2e50b842de0b642d70b582d50b502d30b482d10b402cf0b342cc0b2c2ca0b242c80b1c2c60b142c40afc2bd else 0x1190461117c45e1170458115c4551150451113444c112c4451110443110844010f8439108041e107041b10583fc0fec3fa0fe43f80fdc3f60fc83f10fc03e80f983e50f883de0f703da0f643d60f4c3d20f3c3ca0f243c50f103c30f083c10f003bf0ef83b80e7839d0e7039a0e58394) else (if page < 7 then 0x147851d147051b1464518145c5161454514144c512144450f143850d143050b14285091420507141850314084ee13b44ec13ac4ea13a44e8139c4e6138c4e113744db12e04b612d44b412cc4b212c04af12b84aa11f847d11f047b11e847911e047611d447411cc47211b046a11a4468 else 0x17205c4170c5c216ec5b616d45b416cc5b216c45af16b45ac16a45a1167859a164058f163858b161c5861614582160458015fc57d15f057b15e057615b456c15ac56a159c5651590563158455f157855d153854d1518541150053f14f853d14f053b14e853914e0537148c521148051f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x199c66619946641988661198065f197865d197065b1968659196065619506531948651193c64b1928649192063f18cc63218c463018bc62e18b062a18a062718986251860616183460b182860118005ff17f85fd17f05fb17e85f917e05f417cc5f217b85ed17a85de17545d317445cd else 0x1c247071c006fe1bf46f41bc86f11bc06ef1bb86ed1ba46e81b9c6e61b946e41b306c71b186c51b0c6c11b006bf1af86bd1af06bb1ae86b91ae06b71ad86b51acc6b21ac46ab1aa86a81a9c6951a506921a446901a3868a1a246881a186851a106831a0467c19dc67219c466a19a4668) else (if page < 11 then 0x1e3c78e1e3078a1e207861e147841e0877f1dcc7701dbc76e1da87681d9c75f1d787561d5074e1d3074b1d287441d0c73d1cec73a1ce47381cd07331cc472f1cac72a1ca47271c987251c907231c887201c7c71e1c7471c1c6c71a1c647181c5c7161c547141c4c7121c4470c1c2c70a else 0x208c8222084820201c7fd1fec7f91fe07f71fd87f31fc87f11fc07ef1fb87ed1fb07eb1fa87e61f947e01f747dc1f6c7da1f647d81f5c7d61f547d41f4c7d21f447d01f3c7ce1f347cc1f2c7ca1f247c81f1c7c61f147c41f0c7be1ef47bc1eec7ba1ee47b41e587951e507931e44790)) else (if page < 14 then (if page < 13 then 0x23e48f823cc8f023b48ec23ac8ea23a48e8239c8e4238c8e223848e0236c8da23648d723588d523508d323448d0233c8ce23348cc232c8bd22f08bb22e88b922d88ad22b08ab22a88a922a088f223888b222888321c486f21608542148846211483420ac82a20a4828209c8262094824 else 0x26949a0267c99e267499c266c99a26609962654994264c98a260497c25d497225c497025bc96c25ac96a25a4966259095e256c95a2564958255c9562554954254c950253c94d250493f24f893d24e092f24b892d24b092b24a891e247491b246891924609172458914244c912241c8fa) else (if page < 15 then 0x2904a4028fca3e28f4a3c28eca3a28e4a3828dca3528d0a3228c4a3028bca2e28aca2a28a4a272898a232888a1c286ca1a2848a112840a0f2838a0d2830a0a2824a072818a0228009ed27909e327889e127809df27789db27689d727589d527509ce26e89b926d89b026a89a926a09a6 else (if page < 16 then 0x3ce4f313bf4ef53a90e963744dc935a4d6133e8cf231bcc612c98b1e2a3ca8e2a34a8b2a20a872a18a852a10a832a00a7f29f8a7c29e0a7729d8a7529d0a7329c8a7129c0a6f29b8a6c29aca6a29a4a68299ca64298ca622984a60297ca5c296ca5a2964a48291ca462914a44290ca42 else 0x518145a5165458515d456515544b5129448511d446511544350f543c50ed43a50e542950a1426505541450494054ff53fa4fd93f44fc53f04fbd3ee4fb13eb4fa93e94fa13e74f990a1428106d41ad066418505b4149050412d046410103940750153fe8ff23f50fcc3ea0fa03dd0f6c))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x53b14ea53a54e353894e153814df53594d553514d253414cf53394cc532d4ca53254c853114c152f94b652d54b452cd4ae52694995261497525949552514935245490523d48e523548c5219483520548051fd47e51f547c51ed47951e147751d547351b546a51a14675195464518d462 else 0x55b556b559d564557d55955615555551551553d54e5529548551d545551154254ed53754c553054bd52e54b552c54a952954a15275499525548d51f547951d5471511544150f543950c542d5095411503540550053fd4fe53f54fc53ed4fa53e14f753d94f553d14f353c94f153c14ef) else (if page < 20 then 0x5b6d6da5b656d65b516ce5b316cb5b296c55ac96b15ab96a65a8d6945a3d68d5a196855a0d67f59e967659d166959a165f5975648590163c58e963458ad62a58a161a583960457e95ed57615bf56f15b556c95ac56a95a6568159b564958e56355885615584560557955dd57455c9571 else 0x5f3d7ce5f357c75f117c15eed7b85ec17af5eb57a95ea17a75e957a15e757945e4978c5e1d7865df176b5da97645d8d7615d657575d557515d3d74c5d217455cf973b5ce57315cbd72e5cb572c5c9171a5c4d70e5c257065bf16fa5be56f45bc56f05bb16eb5ba96e95b956e35b896df)) else (if page < 23 then (if page < 22 then 0x63658d563518cf63398cc632d8c563098c162d58b0629d8a6627989b6269893624988861f587361c186f61b9863618585d6169859614d852614584d60d183260c182f60a98296095824608d821605d80d602180660118005ff17fa5fd97f55fcd7f05fbd7ee5f917df5f757da5f657d6 else 0x69b5a616979a5d696da586959a556945a4468e9a3168bda0f6835a0267d99f367a19e767859dc67159be66ed9ba66e59b866d99b166999a1661597f65f197b65e997665d1968658d95a655994a652194164f59266481917644d911643990b640d90063ed8fa63dd8ef63b58e4638d8de) else (if page < 24 then 0x6cf9b3d6ce9b396cd5b346ccdb2b6ca1b1f6c71b1a6c55b146c41b0f6c2db096c11b036c09b016c01aff6bf5afc6be5af36bb9aec6ba9ae96b99ae46b8dadf6b79add6b6dada6b65ad86b49acb6b21ac06ae9ab46ac5aa96aa1aa76a91aa16a6da956a49a8269f9a7d69f1a7a69d9a75 else (if page < 25 then 0x6f8dbe16f81bdd6f69bd66f55bd16f41bcc6f2dbc76f15bc36f05bc06ef5bbc6ee5bb76ed9bb46ec9bad6eb1ba96e99ba16e6db986e55b946e4db926e45b906e3db8b6e19b846e0db816dedb766dc9b6f6db9b686d9db666d8db616d81b5b6d69b596d59b556d3db4e6d29b476d11b43 else 0x74edd307455d11741dd0673fdcfb73e9cf873cdcec73a9ce17381cdc736dcd97361cd57349ccc732dcc972fdcbe72e1cb072b9ca77269c94724dc8e7215c837205c7671c1c5c716dc54714dc4e7131c4970f9c3570c5c29707dc1e706dc157035c097021bfc6fedbf96fd9bf36fc5bf0)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x7b41ebe7af1eaf7ab5eac7a6de8a7a01e7e79f5e7679c9e6e79b1e6b7959e54794de507925e417901e3d78b1e297871e177849e0b7805dff77f9dfc77c5dee77a1de67791ddf776ddda7765dd67749dcf7721dc176eddb876d1daf769dda57689d997661d927619d7875a9d627585d3d else 0x80b2029808201f807a019805a015805201380260007fe9ff77f99fdf7f51fcd7f31fca7f25fc37efdfb47e99fa57e91fa27e79f9c7e65f987e55f8a7dd1f667d69f547d41f4e7d31f467d11f3e7cf5f3c7cc9f317cb9f2d7ca5f247c85f207c7df167c11f007bf5efc7be5ef47bc9ef1) else (if page < 29 then 0x857e15b8556154854e14d84de13084ba12d849a123846e119844e112841e10584060fb83e20f683c20e8839a0ce832a0c7831a0bc82e60b882de0b682ae0aa82a60a3824e091824208e822a087821a084820a07f81fa07981e207681aa065818e05e8176050813604c812204180c202d else 0x8ba62e68b962d28b462ce8ac62ab8a922a18a6e2998a622918a4228089de27289c626b89a2261897224a8922245890e23f88e622d88ae22a888a221881a20287fe1fd87761d4874a1cc870a1bd86d61b286c21af869a1a4868619b8626187861a18185f617a85ca16d85a2165858a161)) else (if page < 32 then (if page < 31 then 0x8e8a39e8e4e38f8e223878df637b8dde36c8d9a3638d8a35f8d6a3568d4e3528d4234f8d3a34a8d263488d1e3458d1233d8cea3398ce23378cda3358cce3328cba32d8cb232b8caa3298c9e3268c963248c7e3158c3e30e8c3230b8c263078c1a3058bfe2fc8bea2f78bda2f48bc22eb else 0x95e657795c656995765599546545948e51f946650e94024ff93e64ea93a24d493424c892be4a49266497925a495922e47c91de47391be46e91ae46991a2462917e4559136443910243890ca428904240d902640890023f58fca3f08faa3dc8f4e3cb8f1e3c58efa3bd8eee3b88eda3a5) else (if page < 33 then 0x9b526d29b466d09b3e6ce9b326c79b1a6c59b0e6be9aee6b89ada6b59ac66b09aba6ad9ab26ab9a9e6a59a8a69f9a7a69d9a666989a5a6959a4268b9a266849a0a67f99f267899de67499ce67099ba66b998264a991e64098e663698a260998125ff97d65ef97625c296f65ae969e5a2 else (if page < 34 then 0x9d1a7439d067409cfe73d9cee73a9cde7369cce72e9cb27279c9a7249c8e7229c867209c7e71e9c7671b9c6a7199c567139c4a7119c4270f9c3270a9c267089c1e7069c0e7019c026ff9bfa6fd9bea6f99bde6f59bd26f39bca6f19bb66e79b9a6e59b8a6e19b726db9b6a6d89b5a6d5 else 0x9ed27ac9e727819d3674b9d22747))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2184 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 8, refAt (2176+i.val)<10165 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2184) : refAt i<10165 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5111, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2184) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5111, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307023295751725597 13585619492080718 205832886847209866 138982644317359938) (.w4 149256751417200602 144469967527649815 88457486557582222 145031929548964786)) (.seq (.w4 157839406218417346 305902279083887662 152634124817862014 143341434818075890) (.w4 205832886858354918 296433152857411394 220328032108872106 152211951028602994))) (.seq (.seq (.w4 114214176661541010 76640910465245686 144469284620535922 35115066484133882) (.w4 152634623063425982 143341434818075890 205832886858354918 112067043111931714)) (.seq (.w4 73115352233742218 71208688617454 112520079615528914 64114973451552806) (.w4 76781643757326226 223707157776112642 161080083552864310 63686103731999938)))) (.seq (.seq (.seq (.w4 156152901362323626 152211968213720306 137436438900183186 14997589027561682) (.w4 258609466460146766 143908546596381178 145031001836290994 260718145017288298)) (.seq (.w4 307023196828406022 9923223474081754 139826889002389358 302374508803854770) (.w4 149819611306987614 306922608830779622 34555479595356169 124870568252867510))) (.seq (.seq (.w4 146018999027699114 16963821638716082 146163589064101874 111960904768490246) (.w4 64952577884621462 154324404899353062 251852245910228494 125187943805162990)) (.seq (.w4 73397943919512918 73959506662462254 150945549931454718 205833101605408686) (.seq (.w4 159389472628870978 147431746789901510 152775201641271470 153901131758112746) (.w4 258046409135687542 142498886783406354 152209636045431270 243658424389804490)))))) (.seq (.seq (.seq (.seq (.w4 120549357667421854 120825532612678890 172757232049130922 152211903796026298) (.w4 129307264115871986 306457004083978025 150100858635621050 78852197142040754)) (.seq (.w4 117734607848803358 161079048442547426 51303270656710454 217793571871985726) (.w4 258046611131142146 137153370489294998 4859955349233394 150241767837602226))) (.seq (.seq (.w4 171633574152835234 15133732016948346 137434815404515826 13585533592082138) (.w4 66925007471841234 306880144339702034 21044809605386470 173008205378027534)) (.seq (.w4 133639163760021994 144751923698929726 36389774209913466 139120220604662806) (.w4 150804812375335186 143345497860022782 137434815410016486 292215301701310170)))) (.seq (.seq (.seq (.w4 166425634165298582 51587567566131134 2463024199438390 280569273463936126) (.w4 45671074011618694 32582569002730798 351863048962290 27796510822432770)) (.seq (.w4 171636013789545230 145883750419207634 13581629467987938 67206482298216934) (.w4 149960361668052846 150804812380311722 147989981006204846 4859637575520406))) (.seq (.seq (.w4 139824285985997342 302374508803854770 152634378253963358 305756748406525930) (.w4 306882790048600338 252241461400641994 109147202955315286 161077682672833006)) (.seq (.w4 153619660986322194 249742613824050999 64670840952134770 78463552865503006) (.seq (.w4 117766403520666626 249746290270996665 161359123209193558 117766755710472110) (.w4 144751365258809329 283525031304435234 165721835157392966 154323657540702818))))))) (.seq (.seq (.seq (.seq (.seq (.w4 109567538721396602 125329132243586170 64107899593624722 63967157759969046) (.w4 117731824659138322 141234646046937022 139823233827411674 150241767837602226)) (.seq (.w4 305756568018292898 153197444174778230 12881846032338994 138843165125185490) (.w4 143909319573704882 306887420012463986 152212290335998234 493223445864906))) (.seq (.seq (.w4 153236962163106194 43703373168580045 51303270722243174 46520888883217694) (.w4 211108388077862 59748988770649778 37508149177947370 172760414534439254)) (.seq (.w4 209209817749195870 184581891203862418 150664062006398826 147989981000306878) (.w4 137436438906736754 226518355496075806 150382509720536278 43000166873239702)))) (.seq (.seq (.seq (.w4 152634378253963358 145879099216826346 196540295610958238 141935803692290830) (.w4 142778485017485806 149261394409361686 295628322028061270 52285632674563323)) (.seq (.w4 92680019232101294 161216955492278358 111399346450007846 140251291723042030) (.w4 205833101605408686 44121741633326914 150382582635895078 43000166873239702))) (.seq (.seq (.w4 143345789921464494 14570781921452530 9927990863925202 143064057170559066) (.w4 147422912044798050 21041622591281566 143908439369252878 153905770170222450)) (.seq (.w4 149261394409366034 50599586364104914 92679052893556790 291262157168513010) (.seq (.w4 147427103995792678 16681586543759466 145879094780297718 142497100082512286) (.w4 145037023483330958 302374508783404282 141935803692290010 152216958975812078)))))) (.seq (.seq (.seq (.seq (.w4 295620750139269578 111959706448859395 50596778614792674 147849230635439022) (.w4 17663063870214262 142497151624744822 230739415136797070 493223348604954)) (.seq (.w4 67065804938355090 306882790190157762 161219348007293158 153194721090802158) (.w4 99295246961189074 134901987235662174 143631233394219546 146022087119537666))) (.seq (.seq (.w4 137436438906736558 145879094770602230 68047003101757854 44829316219867138) (.w4 143913309581017686 12881846304573298 153905770170224602 161219348007293158)) (.seq (.w4 120262775889269234 91096010603956006 70019651449589038 156292650954460586) (.w4 163752742833294654 137434467528806898 137857057934348534 144187633445966606)))) (.seq (.seq (.seq (.w4 21041622591281566 67065805086982158 142778575059231250 152212290487652290) (.w4 177223986219393482 291260688313681310 125048030886567054 64392166324897750)) (.seq (.w4 64252386582398742 161079679961209374 144187633487249690 143905449925482910) (.w4 145878772647266162 14566723047329730 153619665219559918 147849041802760466))) (.seq (.seq (.w4 16681586597367926 159389472632013302 147431746789901510 143345789921464494) (.w4 305756748548215014 170790664375214290 13022583676799946 137434467574812634)) (.seq (.w4 75367697481666802 111536420234135738 143346047540070190 136592013977522406) (.seq (.w4 177229243206405974 202736812433147294 142501785820930126 13018628063170522) (.w4 202771700382109666 0 0 0))))))))
def a0 : List (Nat × Nat) := [(286,560821898512466306092956684972874059456557),(2180,517949694497005573),(1294,19001818541120798641180058312088330175889191215109),(1440,4543205112784712405197649428546476070149320218695258066107573374912191668108107376133342562647625415403938196395813192684609373273636869)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147849041705767993 44121741633327222 147567832868788518 64389563577733298) (.w4 64109269774829346 143350462856365850 296464874412906202 493893470199774)) (.seq (.w4 149819641369141650 306882527998578518 295623649386631398 147424063258007171) (.w4 17663063880306794 269585224257216722 153900826623415742 106336052433457810))) (.seq (.seq (.w4 142782530745866866 143060054210189910 141234233600182158 43565165436931906) (.w4 149397433199169702 64389748223316214 119981292322359074 109570587932296982)) (.seq (.w4 305757109101594398 44406944817811434 43000167010345194 150241768079163406) (.w4 145314276501557410 202737040075465234 304349463714533430 198091255645374395)))) (.seq (.seq (.seq (.w4 142784081207303418 141234418232131966 143345789909931738 78604234585084134) (.w4 63826635019847462 64530112052266770 208367063605482871 199890036163546058)) (.seq (.w4 170793418382711662 170895708380665722 280701811730481934 105769370152142566) (.w4 199782076792769486 142785451394404362 249602301444555094 143627303549471510))) (.seq (.seq (.w4 153617092581204430 138136664655597830 150945549868667050 159389472740413358) (.w4 147431746789901510 145316119053406382 108588337709654250 78604659719473118)) (.seq (.w4 95353296995288870 64811595606198610 161076007545015338 146021425691828722) (.seq (.w4 295628382298902674 29203516471285379 143066909122528063 237674700608703430) (.w4 17807589642539001 105487895175698574 137852462319078354 29203718196629514)))))) (.seq (.seq (.seq (.seq (.w4 55803129261392326 237639666591401430 287043154890657794 159394570873933878) (.w4 149819641369134278 302374508804380966 149397433199169702 69634427460063462)) (.seq (.w4 65241118157506501 29915848733331242 75632279621554 47219323832698390) (.w4 6830134118650554 143631899161067902 51021533704161210 52567614499391026))) (.seq (.seq (.w4 144192809007124338 146023904030557422 43000167028822050 226521559640510558) (.w4 149965021580297430 152212152904126562 69638894081614282 3030282061680609)) (.seq (.w4 15974394291225082 93522902266744826 139126259426330554 149957123345941146) (.w4 145316015974715490 306886853220697326 152212049819141590 493893470200266)))) (.seq (.seq (.seq (.w4 149256691415720338 17812587881271458 135044691876815315 144996922449137598) (.w4 107879526199400026 493223434849026 152216958967816594 126139082560053706)) (.seq (.w4 107882614274460506 29207446299418326 146158005613170698 141234676057183838) (.w4 152631509092339522 64390714625167606 95353537571522338 211460054146812638))) (.seq (.seq (.w4 139824646803360810 306886853220697326 43000166879004118 150241768079163406) (.w4 119987584506597538 305757109101332246 152213875184963562 199785339853054410)) (.seq (.w4 146160299125836566 223426880972196282 148271455977017354 306882528054804982) (.seq (.w4 82263022656227802 97885833050785558 109570587933345590 305757109101594398) (.w4 159389472804114410 147431746789901510 143908464996978862 223460502232436966))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223423913214807041 175853637179086542 94931827562187350 108588337577660226) (.w4 63685661309339614 237639649409175606 161076016135214722 304349463709032946)) (.seq (.w4 154286369830408338 143061699413219106 142497138616504282 237638146130518478) (.w4 145316114746904494 70870690830426346 64248628454951050 111536403053742066))) (.seq (.seq (.w4 305757109102118702 149261394409361386 27622630307731162 30471407997353990) (.w4 150945554163766774 195843948407068151 197810888598555406 67064254535503882)) (.seq (.w4 51300358680285170 133775078069309498 166426377194119282 47218911305467418) (.w4 240878630279382378 144187161078730534 44125396766496386 149957123345942066)))) (.seq (.seq (.seq (.w4 139827253928857698 108581680378351858 71566973541222326 305757109101332246) (.w4 146016499422531562 287043155132748006 493893470200338 149256691415720338)) (.seq (.w4 102111757803294882 155312041246134334 73966314059275242 143908847320242186) (.w4 208364645538926882 2467306339113910 3874629717397286 305339307742003610))) (.seq (.seq (.w4 146016499419647938 147989981000306866 21040836481716034 493893470195590) (.w4 149819641369141650 296467953916514546 90848396218802142 109566095397161146)) (.seq (.w4 64672279720429342 143350462856365866 205833131815932134 221032624771145938) (.seq (.w4 3873452896354374 141943083540611194 4859637521649770 302374508803854770) (.w4 296468091353108574 64248628482875358 205832951428616674 152216958967811846)))))) (.seq (.seq (.seq (.seq (.w4 221069596873531850 165441206292127033 217513583092765270 110974372434222866) (.w4 141234199289206922 43000166873239362 150241768079163406 145316119056027810)) (.seq (.w4 125328685502767634 73256046739654438 161075998954818898 304349463709032946) (.w4 202736657872261266 353645739153547 171073196727669434 10063127735111650))) (.seq (.seq (.w4 143347413411107010 10102469744070666 232432362240020497 145311995873270954) (.w4 64248628447748626 211460054146812638 161076007545015338 139828976204194290)) (.seq (.w4 149256605419114930 110975677975695522 141098632956027338 150246496557012610) (.seq (.w4 143908379225529515 221595945189709630 143630486048149334 66927103372103462) (.w4 150382174676781674 152771185725083566 69456113078699798 10067087796276714))))) (.seq (.seq (.seq (.w4 211464263360122942 139824646803360810 302374508803854770 111539031654207582) (.w4 64953999510800174 64248628505675570 205832951428616674 306882528179855594)) (.seq (.w4 295623649386631398 144188380993460363 3874646891102278 147849063004569722) (.w4 139822842985386094 302374508803854770 145316028859486302 90855414176882922))) (.seq (.seq (.w4 109566095397161146 305757109101594398 149261394409361386 182149802656601818) (.w4 212586197902264206 291823947545646574 63827034460194622 64811595626383122)) (.seq (.w4 111536411643939882 136872123075725102 232428449632388927 83955471773407450) (.seq (.w4 211460054146812638 161076007545015338 152211976862109674 114215911965954194) (.w4 216500346 0 0 0))))))))
def a1 : List (Nat × Nat) := [(1093,1302349495503686945938130411525),(1773,5062854514529282920767866598085956875936972934),(207,89462540032047838663090181),(2163,8113471455213939987007720821760142),(1688,91056985962517302325176388098074091525),(2164,6125718536684112783295105754046505),(494,4103686968179919025127746084491573181190365229),(723,609828541868977307066630903308531852910597),(1405,5030354532139067815474631131996165),(1440,8855040700955792515077),(1570,445704660905496485480594939909),(71,5313265838803558604805),(1294,19001818541120798641214721539882685534558247723013),(463,22107509513641824642790698052964131736049943658630),(1590,1275190456228754074056757431108189941909183443269161590789),(1651,308332454829097996783976914776451954435455802804355100)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 238205287983028685 253265668084271994 143060054330640238 65236209150662874) (.w4 137434467584510718 493893470195590 149819641369141650 70864639221506282)) (.seq (.w4 64389520559114378 143350462856365858 93804922701944538 306882528101335326) (.w4 221067964930396390 143911136540823577 146301019582829146 290276629728923938))) (.seq (.seq (.w4 142782547833068794 221032574129602942 202736657689939026 125328917483031650) (.w4 64671583942150282 64530103417898782 161076016134555418 21044448736382894)) (.seq (.w4 493893470195590 149819641369141650 145320787676827890 287043155132748006) (.w4 280249711800689170 154320612445587510 110978134840772570 280250149810671858)))) (.seq (.seq (.seq (.w4 154320612445587510 152631947448092634 232573115816707950 93523293109293042) (.w4 78467074827686678 17671108275668954 145316114900516878 153335535947944430)) (.seq (.w4 14148449187201310 287043154982011302 161219785960792594 152211968365237890) (.w4 141236351082238098 126741427971400138 144752967283968754 252982732939792274))) (.seq (.seq (.w4 237639632236119510 92397015197749250 97745756988052878 64113547431184566) (.w4 44402984943028278 141938114452852790 141234418232787346 55802953279280858)) (.seq (.w4 493893470195590 149819641369141650 145320787676827890 287043155132748006) (.seq (.w4 161641998414586386 137295606941422058 73115429601444243 69597735365842534) (.w4 140251055578746938 146016748574541038 144192809006075898 92397015197747818)))))) (.seq (.seq (.seq (.seq (.w4 117166357975866546 108299681346029602 186977374758962982 137436438906605486) (.w4 43000166873237042 150241768079163406 305756568018292898 296472807229034530)) (.seq (.w4 161219348009656286 137295606941422058 297421386061254450 63827773199291098) (.w4 297310300011562806 60306858000589078 15411229568860166 137434342893486514))) (.seq (.seq (.w4 149260866262732834 15309370251874110 120405304483320317 110971997113747826) (.w4 231584402584307510 234822657608196406 28785968405487946 67064254347935918)) (.seq (.w4 143904088286363658 230740961198802622 144752932786344738 105908179222466562) (.w4 140249629592193994 150667180175463130 148130516634243262 21044448736383126)))) (.seq (.seq (.seq (.w4 145320787676827890 136589909432406502 14152005301374938 306884280409461230) (.w4 302374508803854770 152212165788897374 129662111088976330 238764269424676362)) (.seq (.w4 201469195764829758 44404281882644506 143908538083776926 93100711277039602) (.w4 70585775403633250 64107873834963690 21044448617760946 493893470193202))) (.seq (.seq (.w4 149819641369141650 145320787676827894 287043155132748006 169841151112192530) (.w4 63827837679244493 70583567920071562 216258269348770 52708038434949718)) (.seq (.w4 230744259956510714 252980035642264530 155871499395077914 137012697364894018) (.seq (.w4 15274374889020418 150945558445759666 137436438907785134 43000166873236054) (.w4 150241768079163406 145320787676827810 287043155132748006 161360450423431698))))))) (.seq (.seq (.seq (.seq (.seq (.w4 14148307509121518 146160002911867367 140809422801801278 92543662608158774) (.w4 172618921206417974 90994760079447602 64671218925376234 174165036357322526)) (.seq (.w4 148271533261260854 21040836493643586 161646336326045942 305611887796621802) (.w4 2467306339107226 287043154853298286 141933905320546410 493893470196198))) (.seq (.seq (.w4 149819641369141650 304349463861334050 89826242310246546 211600379439550286) (.w4 200770791051169846 143908490713436186 199924528079113538 78603861017829666)) (.seq (.w4 88455747046411522 154320603809254498 17668260885238574 160792655742176202) (.w4 141943083531829358 137289851662307814 147989981000306866 4859637575520406)))) (.seq (.seq (.seq (.w4 159389472632013342 147431746789901510 152775201641271470 152212028494778346) (.w4 306886853220704714 161360463321698450 14188323719418350 92398561302091609)) (.seq (.w4 70583237172727862 186974462771143178 152634073363058606 163611885167644650) (.w4 109708572389843467 110974372337752742 137008925343584746 144191658066120562))) (.seq (.seq (.w4 33848931652538430 150945558452575218 146020068499194454 143348457148320850) (.w4 145032152916625950 76779569264532802 27514181151297490 70722544367116582)) (.seq (.w4 70863290402933890 306600103760564926 43000167027771246 226521559640510558) (.seq (.w4 150382509720536278 302374508804903062 13022575106002978 143060075804688726) (.w4 306886853220696466 137434712475242726 139822787218669951 251148030180363395)))))) (.seq (.seq (.seq (.seq (.w4 168821942361458662 146018582424259138 66930032405580882 12033474146668482) (.w4 202732783753298290 306886853079933162 304349463709032946 42996649375764914)) (.seq (.w4 137439385116673238 150382591324917922 149397398839431262 58899636422940378) (.w4 59747489800324794 139122222149862862 254813750386037434 194152280839490610))) (.seq (.seq (.w4 70723897237768334 63685721462343494 63826407386711854 88456215195879902) (.w4 150661940387056514 205833080133456062 149397287095308266 251183845968777154)) (.seq (.w4 50174347171792253 177682086249824274 150804795199783818 305015322149851330) (.w4 149397287095311846 36664114234232978 65658219537436698 42999806029007922)))) (.seq (.seq (.seq (.w4 145315642311643178 41307695218528402 177126695435960322 142502730812428986) (.w4 80294982813158838 161361455469365762 70722780629373426 64107869479832078)) (.seq (.w4 305051205479630614 137156346906740494 148130718497050794 47359520027252442) (.w4 141935803610236330 145596649037832418 173180093047836822 19074145322602322))) (.seq (.seq (.w4 775337444090066 289717128530304394 150100832855721498 55804005549674674) (.w4 128285417435137806 109709113565449814 120690017883987430 64107890975902630)) (.seq (.w4 141234658821605910 121810342851973362 57351794691639682 138983490469430038) (.seq (.w4 42999909244804582 145596649060241234 214592098996392086 161078988342888961) (.w4 214557000444086034 250842022 0 0))))))))
def a2 : List (Nat × Nat) := [(788,180357708123258735649004327935009279623002647786258448),(800,826978101976129869007102009375),(305,63225140092933),(1784,175866147926382374929634032373706736561938034937954309),(465,9642768538027822803412862268875530783521757866568166379061274),(2167,393621396988472532063628194525717757063400298289291269),(2058,26415509344108083904228811005422352520538900646852709172109341),(745,322534231770556930220017244147070538152842642305663091),(1524,39097789408417620512675790362880087887770621968389),(1913,440989428235514688001591231730934957904438378468354067109421773195152518210240517)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143347413549391333 141937972655886378 85642972919701730 149256541013741530) (.w4 104925125650456039 166426506058996646 269305429578155026 145597306319474606)) (.seq (.w4 43004341583417494 149256541034320214 90005392792002023 249074385656808494) (.w4 188942081812403417 88455459260270682 249043827034753534 90708655029686558))) (.seq (.seq (.w4 67909190637389598 145313396155420870 137293794506510434 296186375780766038) (.w4 149397287146292422 150382217684388226 149256463662911318 45952304083541479)) (.seq (.w4 221177529537593346 141093921388562150 295620797293462766 62840691128045767) (.w4 231024828551729178 140390161001945326 145596649126298862 186938287414907030)))) (.seq (.seq (.seq (.w4 105348806966319898 138982451036625086 10352471226127818 45956019117031430) (.w4 147426829191677690 143347413417529454 85643320907600114 100981911845408730)) (.seq (.w4 174589769028706514 221174041848257610 63686477499801798 269304901344495382) (.w4 67064026973016026 205833166032015186 141093891319599082 52144684733501318))) (.seq (.seq (.w4 43004341583414834 70679118057618 7811972394713366 168678305793378022) (.w4 133072932586461974 188523614525655134 150101447095682850 148130722783629490)) (.seq (.w4 145597589729122010 142782947330560150 199888142229639314 138139568015217130) (.seq (.w4 70680138388691 62144167428424650 106330387392565274 147990058317975410) (.w4 295623649236160626 34130011334677743 150945558453616862 28499506916139487)))))) (.seq (.seq (.seq (.seq (.w4 150945554162978834 143622798168858087 269305412549548514 147849230635046486) (.w4 269337680591655058 130258991270795121 100985296200077370 144754612268240882)) (.seq (.w4 9081977033655374 138843165294265326 49470732673425886 6123611941831474) (.w4 70379512070502 60307867038842898 54819087869347526 140953398636906214))) (.seq (.seq (.w4 86490636401316538 150665204391550026 149397360184725694 141935460091629482) (.w4 287176410640883938 19074518864301910 43001055940251610 50181046220202194)) (.seq (.w4 61012172956307410 52286994194568662 133775679385571314 211180563520622526) (.seq (.w4 140390246832214190 296186375762412782 146299778224948422 150378648672732594) (.w4 142540913049666078 60165587713328817 168678181212587750 65660654827147062))))) (.seq (.seq (.seq (.w4 249744421963499930 153338164446303626 150663830069252370 147989972410372286) (.w4 152634180737241202 296186375857442858 51303279255163222 150378648533934050)) (.seq (.w4 43001055934218782 120684408541480742 108300265455554170 133210796599216086) (.w4 143909804971984686 44404122971604850 202980690481450886 27795892321190186))) (.seq (.seq (.w4 35401433452844158 147567863033040906 149397398839955566 142467246980661790) (.w4 114069707950722694 205832886880246898 139268504589504490 149256665644208374)) (.seq (.w4 171630408713934219 249778412399823250 90849830626462205 169945226680669662) (.seq (.w4 130819560745536682 250303596678679650 146302539821030330 296184091007586242) (.w4 205832882555912790 145597594032738282 138138112003739798 287043154893411566))))))) (.seq (.seq (.seq (.seq (.seq (.w4 296500015834796178 168675475432081069 210299039741055162 149957123176077606) (.w4 142748919380775090 138979350056078526 145597538190562046 142536210060480662)) (.seq (.w4 145034162999204257 10634835276403866 145989115726073718 143063404316265602) (.w4 287038559461905662 189119683006107510 145031023296320937 44124911435453694))) (.seq (.seq (.w4 136168096312006950 249146310253416626 266318117778295758 269164666417120454) (.w4 143907249461860918 4863047722145022 147286298001342478 165301160223642030)) (.seq (.w4 114774902957740322 142219542113227026 101122589178401010 165334716881505370) (.w4 195137748137870105 266741880742547634 278875664786596334 355608443289734)))) (.seq (.seq (.seq (.w4 188804200423821358 120685761501663322 123501545254784050 299986163366432098) (.w4 145034223126776894 238765111335915514 150381358683594330 141515794678747186)) (.seq (.w4 121531084069211866 144153725865102694 137852913269673398 138981428833362254) (.w4 226100910658228250 147145753609309354 130396635333202474 150379958473919846))) (.seq (.seq (.w4 141515919097925550 139686615204040410 111540855903980926 143067802441811758) (.w4 144191279978974158 251009736578499066 141234731893725826 287038559367794634)) (.seq (.w4 139691112043843446 171067269647372214 156152325828579522 109847566142737790) (.seq (.w4 9785611845079270 240310573725454134 144186100150505498 266911749953883574) (.w4 130254519111976726 152637466317360782 137856890434949366 10489261602185550)))))) (.seq (.seq (.seq (.seq (.w4 150946176819724298 143345472085893214 251044203703505126 161641929788821505) (.w4 280142396687712762 251008658555476930 141515807575707470 71676710162310)) (.seq (.w4 147427125563949838 291541789634007214 156152617886879662 64109982644505106) (.w4 144158033737616434 143063988561450042 13027544323129866 114775779169600710))) (.seq (.seq (.w4 251009586264871174 145877758961977306 139691112045158366 27795664697364406) (.w4 71676710162310 150945601427538702 251045066986426462 250448813871012973)) (.seq (.w4 266350027346514150 174589074196202694 143345441988615118 139827210976825574) (.seq (.w4 145034279075485563 211462476464461222 130819560697302058 256217796669015838) (.w4 133779879940264750 143345472085889270 137856581197566062 4859762067972430))))) (.seq (.seq (.seq (.w4 159386058113876566 171067256762074306 150241767938134246 140950416999288994) (.w4 90708070845452146 170367662574339870 150664143632276486 143345472085889214)) (.seq (.w4 252452514878788282 29488749583077393 146157769347892902 141934528086740302) (.w4 125192419260305306 150804816675408402 168678129931325490 146019544477273946))) (.seq (.seq (.w4 128285898397683942 161079048465878062 64107878112103782 144193259958507358) (.w4 135322816771588618 47219474031121394 159389472883937978 60306655906432614)) (.seq (.w4 70383777285314 27515031550758734 152634124870295886 150382591324786562) (.seq (.w4 143345472085889218 147426769189670962 152212002568736878 111259772884390655) (.w4 55945008392407866 42999634229534946 3722748956726 0))))))))
def a3 : List (Nat × Nat) := [(1769,585324720746527759701801478714336919937029),(1073,48048282581122206227214269684202007487746840723485),(1583,27018086564588086920811563556425467383230786805275409678336005),(1339,18270922748552753037024658260934538595576999829509),(2167,6369171847782075268257917989806109),(1500,1257823553696530538714033987708),(1332,715987334352689922571002409292839916904453),(1774,49850106757185776025361968662384451589),(2106,3224557708462331248501117115936725201100287649497131245573),(476,115461787237162616701567055),(1378,87399073479766407383489377044573306890),(1012,691504950054108008779961519758772651008005),(2131,4056927616625420323185431603920901),(780,10993697431072469897407435266482248),(1779,381668780492494054482912444171672569138964760397889670),(1215,42040993738565974990878569779232612357),(2071,90060105639448637911242420229254652050),(866,23204014854309872253829376491989154818729590521861)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 174590964024544649 105350907118422546 142219542124890518 145735110303748650) (.w4 287038559391388198 49439371907239798 634738231023622 62137450149117958)) (.seq (.w4 149960361581676402 271099309764445502 74383093437631130 135325724568522382) (.w4 121922124735646910 226911719720944838 116745936542730442 130361662411312382))) (.seq (.seq (.w4 112946973442248318 250024123202733846 146019273982025242 47222755384433670) (.w4 161360459026599982 121534752001954346 141234645982318518 287038559367794634)) (.seq (.w4 33851792042692470 171067497413151934 114811753785921546 146015932335197577) (.w4 130823537954983874 256217045049739406 141515047257051950 142219542112833782)))) (.seq (.seq (.seq (.w4 139268504449257450 33851791946223578 144506861310513918 109149741302226545) (.w4 225958029848676142 129025174958444114 43000622159437829 137995025083073246)) (.seq (.w4 225993746812437746 3589452392497293 147848942772755454 95040809211727982) (.w4 108020405418527482 150945206260007630 143662165795344302 21326593537017033))) (.seq (.seq (.w4 149822875577025778 148271460277751982 165863172704931666 143029531070763622) (.w4 137155818670594354 165898899416092522 142779275048459793 197525737219363434)) (.seq (.w4 2467173136929330 43846640544453042 212426952344770 3588941248790530) (.seq (.w4 78465442723336042 150101107758140458 147849234927784110 145875723226910830) (.w4 492849774403550 295620406535069922 111115595127230515 130254519069777314)))))) (.seq (.seq (.seq (.seq (.w4 156152905659387526 111397624123527415 238765858569001410 121531483569068754) (.w4 142219542118992730 142254348539858922 276760285885961609 149957196409800078)) (.seq (.w4 276799975813746786 19071632842494729 147990955959291967 231729507034173554) (.w4 70392383866430 201082992196518034 155308734053291785 297733221237068102))) (.seq (.seq (.w4 64531237302766678 76633536007440150 73820031792122002 141234306683049578) (.w4 152634180737241186 80576771326805870 112629533513420762 142782615478830402)) (.seq (.w4 161043203737849794 301959305899874858 141232116312375918 143486845228095194) (.seq (.w4 149394886287888358 136726639805366895 21886154947625150 80575431438044978) (.w4 142923358408216550 66925007329234886 71689487456550 35538000420212622))))) (.seq (.seq (.seq (.w4 231728515890611174 149960366115587506 147567755659251894 141516103787024490) (.w4 5985550306316166 59181116736471250 44407142195070658 150379610609354490)) (.seq (.w4 178671156119703402 77055748478142250 163046791945984250 147990955959425275) (.w4 168645768298303602 139122273610833882 167551044480602186 64389563532907870))) (.seq (.seq (.w4 228489934482247718 138844556831563210 164034561487868090 303786831586071066) (.w4 205833135969210350 174694740065062830 70726942362374450 152350948990325718)) (.seq (.w4 66782350131663386 139120611564360551 144330514240835658 70162751197221642) (.seq (.w4 18789169986736546 211121330916158 64248512474318630 161082243910011274) (.w4 66783075860945294 147567845842423634 146442332506100290 143491140192375310))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143202806157219546 238448822333411558 114353695414748930 158862042178719630) (.w4 304775764936691701 199501099922690682 144327022345396226 300971416099297378)) (.seq (.w4 141512616194410106 150804812380311726 230180558242254958 161076016135212522) (.w4 145458475738534426 60868978887823510 212688947316358 60306015946213050))) (.seq (.seq (.w4 107038563054684107 249319525193420806 138842018451889822 162626636850073834) (.w4 230323924246667706 226380723477876654 64248628476055518 152211972527296994)) (.seq (.w4 21010184561037462 300967722345891382 148271460188226266 93665184863323110) (.seq (.w4 21467546056859590 288306833186295714 21041845833105970 59181907002720262) (.w4 148271460280504494 145452922252234826 21502296492543998 100141382402377897))))) (.seq (.seq (.seq (.w4 107034418388998370 78604977604726714 218250620779564742 168675320804476589) (.w4 168362300458078394 166425638563811726 219625255087444386 63122904696033354)) (.seq (.w4 162626636847711206 230180558177771962 146586282608761234 125330188814981410) (.w4 163049295909553958 149397282929577966 353588616728806 30893255287572038))) (.seq (.seq (.w4 116605362188522106 112808971871391242 219906730165079654 114356817969746318) (.w4 70162124194515826 150664074891563046 162626636850073834 230323924395429690)) (.seq (.w4 226380723477876654 130677848238526438 161076016135212178 149397489029943834) (.seq (.w4 137156805450897114 51304735353016102 62137458844565518 47218782427875186) (.w4 235814421563379786 164034561477118174 64248628498468730 142360348342424034)))))) (.seq (.seq (.seq (.seq (.w4 168678842764953050 255830094343770210 60590931283874517 233699841421807502) (.w4 37510902226027490 255794824126202534 149960297253638258 64390856364200122)) (.seq (.w4 138842508132157218 230321269892390346 158123367921553326 52708811600761218) (.w4 143488893877686278 168678842764955598 23856149039845527 47219474031743207))) (.seq (.seq (.w4 152212032724998702 42291617419691698 149400014512914514 157700751735588314) (.w4 137854992001995126 162626636856364922 64391225805312698 143486845247883042)) (.seq (.w4 149437049973444558 61436344169074769 237358853189734374 146579384759813810) (.seq (.w4 145601691465226642 139264892377436582 161076016135211838 143486372788506398) (.w4 248757987163082702 22314234173394910 43276818492890786 136167864483254438))))) (.seq (.seq (.seq (.w4 2608116880445526 162626611185130046 138138223669612610 218783609205595811) (.w4 162624111326727962 146972306697423946 24143426609683350 110692519449268298)) (.seq (.w4 4434921166409670 2604831349997570 145601021411007038 161076196600254990) (.w4 143486372778283094 138138094847987662 163473733243412131 143172210027729422))) (.seq (.seq (.w4 194010963470130278 174303394491605218 67063309469419202 146722609075520174) (.w4 234684286718381910 146579535235322286 123924506144874462 163049295909553958)) (.seq (.w4 229336206336528426 123822827091988462 145171765098648293 181204002633750882) (.seq (.w4 286057683319200202 150663649637505102 144049129471938750 287038580753108822) (.w4 101262785602064246 8730659456894 0 0))))))))
def a4 : List (Nat × Nat) := [(866,42207532432966187468360120369968054300),(1793,2832499553819516991412683620931824087841603589),(1612,1025072690098889715704008917022),(1026,42208120823414556256564877895563321349),(916,23295503718661094943716165216750337553208897126546),(1605,23928639510089306940137256404486594565),(1820,2920976502695230895287035211423749),(1020,40926885455455741196836025596058092977233817083921),(306,23928639510084470314381982613861703685),(1177,18816832016892861145278),(1036,3334886164350992546576621880069052314136723234213861892101),(1085,692856442334831445110157319168597039530130),(1010,23386869866295123067762373299416209435954173075528),(1966,1393953123574260644989272935912553247481765893),(863,5760699550605507721453485930266629),(1428,371609614861178368910679940629776895926277),(1014,20463476285030384181115648860779533154559363088389),(475,100949475338874793977307167),(1039,2085289836356018324842945298044261026047852549),(1598,4462627821222825586242883498950801),(1646,703211603286843506405480284165),(1241,22107676770592441489781871889846930659283885604874),(1008,4482910230826477234141133212467205),(1128,63142812754585309198687040632938569773),(972,425889156689293868768774430725),(152,5531103432963530091954290539964373206380699653),(1550,35352914538276441669722192100222522630080562413598),(1182,115461787295710511368888367),(1462,33400748079781476723335939093363408901),(1081,747754171181718906548791885838),(1061,42207126975438643289691784855184572446),(498,5152237177200495930183072554016779),(1672,64306292913945372521020884464771842144),(1960,345760784020491982112353009262216949874699),(1629,932357280769867786),(879,2832521345184861979175032110393250355645595658),(2032,8317970175370975907035519280717895768727442804494412987685063157140756792581655224362)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 64248628498472897 158967436392862178 286088473947344962 121104615220512185) (.w4 42999788790161414 2463638576758894 141098061729563890 150382587104660926)) (.seq (.w4 147849174818033614 143486729352319086 146442208066605126 139264140883597686) (.w4 51863337757155538 4582770907221922 24003560756151494 150100867141926982))) (.seq (.seq (.w4 147989981002928306 240731639410630663 8655864509301094 7810937046630418) (.w4 238059310593148614 142644687913288786 137432629266026462 149961233585479274)) (.seq (.w4 145597791587733678 158971752819655998 295626093075959670 137575123340008123) (.w4 45110589196665718 56789305426774302 23718654356296342 51018299507022846)))) (.seq (.seq (.seq (.w4 211121264984654 146861418138896050 135323237704601682 85078373871325118) (.w4 64107908174907686 240733632119113706 150100837304306282 168678477696536750)) (.seq (.w4 148271460269101054 164456134010673678 164315993526178030 158971752819658794) (.w4 295623344374091842 64109012099570363 105521151038265118 226661618505682553))) (.seq (.seq (.w4 146863690237288030 178246883141687606 140106607121075126 49473657549033486) (.w4 142078658468316142 195134058975404390 20760482762790282 637805026018066)) (.seq (.w4 140809422615281678 42997151732664006 24138525862728538 286056291760407790) (.seq (.w4 148271593420948798 234684205243502702 229336206336790950 143486179517996706) (.w4 139264140783718350 234263520702734546 194013377241743918 137148946552391218)))))) (.seq (.seq (.seq (.seq (.w4 60876666737721358 44404724264273594 17807722675376202 143486729352316102) (.w4 146441829886132746 295624241825388918 633548484417679 61010613887632642)) (.seq (.w4 237358127195557966 80997635314748926 230886698093318118 130399474322579042) (.w4 71286641054780506 121108527947123738 228212806069193758 147004436293426766))) (.seq (.seq (.w4 168678224286912430 146582537400946518 139264213789122526 276451942752128810) (.w4 247178652503835642 67772748112136370 139120963656288046 70722741890781158)) (.seq (.w4 273954577243644294 276483157631109362 27655915049779558 60306020203298818) (.w4 61436992522356422 142360279610760782 147845274965840570 159251629972066414)))) (.seq (.seq (.seq (.w4 145597581022793710 136592482077315142 229336206336532446 273004564745748990) (.w4 232292754583787693 67485745432698826 64248628447742782 93809866227916234)) (.seq (.w4 143486179505150094 17807722664366030 145597907552903134 17951028550898086) (.w4 226518320227520510 4433233070982366 142075853854146670 147989942258047118))) (.seq (.seq (.w4 158970155222634602 17951028550898094 150382582852289034 139264140783718382) (.w4 12455621237514450 283234429521428494 142925931091263850 136029965956087882)) (.seq (.w4 146585307622611870 145597087331324386 146442319620675958 52425412393635914) (.seq (.w4 143486085145628582 139264140783718350 209909983213952675 215681813792753134) (.w4 139827283993497514 145137166011535886 239608694351797578 147004603828477278))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57638463524508770 3870437696800318 53414354358306278 159952491286827014) (.w4 145601021411004854 64248628492045954 63685661350239422 163473591500739042)) (.seq (.w4 53450024170229742 205097035467791017 146861323621826574 97605801347454050) (.w4 247068889407752898 91973570124259402 77760209084551002 116321980208454922))) (.seq (.seq (.w4 136445053175271398 144330879317247470 159952663236120518 145601021411004862) (.w4 64248628454951446 64952912942665042 63827786252355378 229335892805879570)) (.seq (.w4 162626512287633958 55944853613813970 61715121810769506 159671278441795662) (.w4 140246364271251902 60306166287638418 56083891257673042 149960365982942758)))) (.seq (.seq (.seq (.w4 159953303174582458 147739966774383030 77901672430901125 80153240385034958) (.w4 136445053075918058 102250146964643146 61295662518438794 25827212582916198)) (.seq (.w4 146582361329176494 130679720908234094 161076016135211194 143486858196356894) (.w4 263816851203919822 142926347572549790 136030086272716774 123223653354773406))) (.seq (.seq (.w4 103939112832404038 125330472260799826 63826433181158694 64248606967269158) (.w4 136171609704697926 162627156612681770 168678224286912430 142082914912505854)) (.seq (.w4 228210164603718995 65091090613470898 136169281832420530 143486471576031330) (.seq (.w4 145597907580293070 119562606147963787 64811578395658774 14434029189564194) (.w4 246926880651778707 78745942757149698 74663211211622410 213857487884193098)))))) (.seq (.seq (.seq (.seq (.w4 162767155339528714 261565537784631534 72447038201859018 296889904424751061) (.w4 78745925577281382 90988734049618950 296747204026501646 161081359147665610)) (.seq (.w4 2326538785987850 44128115389959974 492583397163794 60589346366488582) (.w4 135743143754141774 150382582727380742 142360279611543738 147846091010019866))) (.seq (.seq (.w4 103941797146333294 146579535218018886 158968140745351134 295623563352149998) (.w4 285351367461210651 136445065960819658 244675454337879978 78782187974103082)) (.seq (.w4 106195143196744549 109144707637249946 226518320287292202 4433233070982366) (.seq (.w4 285349627782430834 44548004376676542 142078744632168518 159251630069846122) (.w4 244675454313501154 146442207934878234 78786830818283502 43278115762537689))))) (.seq (.seq (.seq (.w4 2328492901335042 205939377352282278 265650983738737358 261703736892917974) (.w4 275079390446817310 246787384231137206 106192544639293698 14430838992340890)) (.seq (.w4 72555090910580702 101684899147876546 71286323198887770 90994253124013082) (.w4 103941797146071150 144049163824730030 145597907574788526 146579453636314430))) (.seq (.seq (.w4 146441606651912158 92539204430662994 91030992429584390 65093835059696097) (.w4 79173900716313122 49329892017377246 774071265334566 145593054114939018)) (.seq (.w4 158971752819655922 147848921390190454 144608853789411203 60314580098425070) (.seq (.w4 58618965638840330 150945549868667050 287038580753109034 295623619176370598) (.w4 108442218631438575 78778855032164382 0 0))))))))
def a5 : List (Nat × Nat) := [(2049,277698992730346904865759263413821575086085),(749,300086936857001395385402021938856230960153167439282206),(1964,85737802186070670292809927236696383500),(1960,628935202294991450790666272815),(1706,1247918824308831417897070371000),(438,5030542699629280733159742788673584),(1049,42205585299360711627186733035280277515),(852,5152244608166126453387553921720396),(738,42207877432018292025012825888345620491),(1858,64306313235967243635252181993044328590),(1700,85737802186070670292809927236494958604),(514,2636073438204310584489939199840840343131168923533349077022),(2027,2854823451513022681538791392033436433286144139),(1221,18818116023224152079654862999526296080614030393352),(646,42207877432023432062945255933277487180),(470,759549791354502884181894077250140472655918),(480,1250660795617638147798661849401339850210823184014175731717),(2107,285116683327563197551136613445247437075774741212758021),(559,54736343041407011456363311381765499770329211289487952993225924850675349954605)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 296606037102233789 142923272508082958 304345258816373454 150804812303241026) (.w4 162767241185005486 146579535219200234 106190684982288350 303788844808376402)) (.seq (.w4 35818736744075294 64389202755651194 161075354710114314 150804812377429238) (.w4 159248812567105454 147005157888299546 228632566084049251 141797162145091662))) (.seq (.seq (.w4 228212363839870606 66220319129800186 142360348322106314 92539749894787610) (.w4 233140618639020038 146860971441718530 190496756847153234 149819383659826962)) (.seq (.w4 159249057386401958 143200813202343230 139264596160483398 295619354141327706) (.w4 142925707755818771 190496756844004418 224414315538089682 161077691216107454)))) (.seq (.seq (.seq (.w4 125187982409139998 135748774435294238 5136920473175450 150101034781311102) (.w4 142360348322107570 145597946229756470 92539204339828030 146582430024925574)) (.seq (.w4 295623344308559838 256778762422488851 72333692967778 161074104854185762) (.w4 135745802420819190 160938216557449190 143484693403996070 144330690364510158))) (.seq (.seq (.w4 163049240147467938 119983177884438570 43004340462264530 211121304442102) (.w4 67062201384240834 146579535168344138 119983177884442590 139264140783718342)) (.seq (.w4 34129079479078227 274796793350164282 209771182845398106 160549109614578194) (.seq (.w4 213571103592750689 274796794548915294 224377259595206442 128427766577171590) (.w4 117026621139787362 64389383115709386 101544045676267294 100982242513062718)))))) (.seq (.seq (.seq (.seq (.w4 136590042588190646 105346663782615618 214698940523648951 89972992629346786) (.w4 214699348635228086 160549504753666626 66367005220081621 142923332683237618)) (.seq (.w4 51307252001873914 282112536837951570 150241505902662782 148271460274605998) (.w4 20759352966709250 3311499245063998 43703154305077678 60587495219861798))) (.seq (.seq (.w4 44125791909384358 145594527340625934 119987129240717890 171352167846186958) (.w4 61009720576116454 44407825138386802 158971752819658826 282152501488848962)) (.seq (.w4 90990507842806121 58762297550114846 119982877091627302 226518321222320222) (.w4 149957642826220754 44122557801631842 47219473951817742 139264596160483398)))) (.seq (.seq (.seq (.w4 159249615729001934 304177507300610114 137439432422662594 136445091797213010) (.w4 3308677659559130 60868970156590290 44404724176717498 141234658876788810)) (.seq (.w4 92398329503617006 159252888491855186 287038580753109034 168678348837032358) (.w4 304072626352525410 248582488418748254 141797449913667490 228212625812953646))) (.seq (.seq (.w4 109145012570230250 161076016135866150 47222403345879506 168678129931325510) (.w4 247776626913644642 137432977156542414 267370894804193262 106188511861348309)) (.seq (.w4 271275265002770406 143486179505937282 144329114088574926 301221568964661290) (.seq (.w4 247774900474809770 92396598598109070 276480640823891895 141802213032398706) (.w4 142927322642980526 247773246912400438 143486179517993130 144329114088574926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 287038580753109034 271315714885489062 184156813888520497 61433316007287418) (.w4 224379145128186038 119137679263604398 145143969239994546 60448590824316546)) (.seq (.w4 38353742328824098 218921464756248194 276340014859884694 71286641163964626) (.w4 147004436426066974 271273967806783122 144049421529450378 164316023525281578))) (.seq (.seq (.w4 139268504449910078 267335375426491066 158967436439916518 142364389889215826) (.w4 142892014807486446 248617203645619858 288727284671647826 101264447752575534)) (.seq (.w4 65094844373208094 161081080056186658 267337376877190686 142360348322111314) (.w4 144329955854061566 47221870638735010 139264596160483398 142892345545527362)))) (.seq (.seq (.seq (.w4 248620819936123058 160233957803233362 123081898075823782 125328780068981642) (.w4 109146292404947774 65093164981094182 230323451705493282 234966998657866126)) (.seq (.w4 146579535346339930 158967436508336666 143486179514323374 139264140783718350) (.w4 275920250521324098 140950477120053458 208929188998480594 115760061207221766))) (.seq (.seq (.w4 68333034992111898 235387926880782602 162626611185127494 64248628492044822) (.w4 83951855336098938 136168435634210614 142360348342819190 221739354005609199)) (.seq (.w4 187960600202910702 183457631964565798 245944290799065838 90848108280481886) (.seq (.w4 110691999605000330 161078528690948362 68332493866999150 162627156551211382) (.w4 119981528731685406 143486179634909190 275955426348830670 28499554049131309)))))) (.seq (.seq (.seq (.seq (.w4 142637850350132450 137575316766269282 150662227999918402 147145259719528642) (.w4 110692119950200978 158967462257692742 205125054829723847 41728667445297966)) (.seq (.w4 13300627075433622 159952762008572078 120022914922647978 140246644516658985) (.w4 81140850830808162 283660893985247190 92680023527720682 37647490864712250))) (.seq (.seq (.w4 150099909496213478 146441572279586994 154467483177390502 134903798671450322) (.w4 183596539784007534 62284995368526018 25551943843909706 775815027426350)) (.seq (.w4 4855458419507346 159108285617348490 140248507613552850 281694778236539606) (.seq (.w4 60312930936491078 284078755536766442 150804816675275822 146442212233255446) (.w4 295627183997784486 296324489221412019 229757546907242306 64391015384419398))))) (.seq (.seq (.seq (.w4 33430897192175394 4856442063363918 89860901347462106 62278879346368434) (.w4 149964403241192046 149259276989173946 116320313750262186 143202488444981318)) (.seq (.w4 83953573395895474 70864097848657718 154464377972264378 212588355031864414) (.w4 64672279793438638 63827786252355370 64391388909995794 275920284897969954))) (.seq (.seq (.w4 158967462167908350 205237846119354410 146867435464229742 117871784826570970) (.w4 143766211348601218 139120143341783358 234966113893554926 25546738355212434)) (.seq (.w4 68617615280639210 119983044766011366 90848026626296146 163332171100915678) (.seq (.w4 143486849563693350 111538804012554138 109290560360351534 130678372212213526) (.w4 145456409785468710 146442504286183074 225939878 0))))))))
def a6 : List (Nat × Nat) := [(964,22016522478677832932293856042282943584641390592005),(646,85835910111118946629558277),(1525,497705094875195538962935562378),(1140,329426731947800910129774962705859574063114),(1517,329433378250083681309218776953094231171118),(1956,3164370372722814123693615498895365),(1963,737774213208522189764017075385167596634227),(1952,73444978759025725395580924039243857978),(1960,76774316686400323582845004),(49,2636208144719292100235331720139869790701082260834989096991),(852,197482142695666265499615284582133832221020162040050183021917708333),(1610,46405398002878018540901301582056527696200990973969),(1324,25513084026654151969543042889744583187700186865507513235922961),(2004,10684759422292077335481450032006912706673001926423028504420381101121585169),(1723,35352903344341551049061661823459589823688855855138)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 242605267357208617 32723366565846961 18093376545689674 90006054191563702) (.w4 116321628148145298 142075274204876774 206959190468267346 150664057742890906)) (.seq (.w4 143486179518517438 145456590271352782 149259276977381026 163193207455420842) (.w4 145597783005532706 118434584412751838 64952912883812134 64530112052266802))) (.seq (.seq (.w4 63685661350239422 281831249787461842 282253227070789646 211254648701858) (.w4 149964837162123278 138138992479506618 25551943843908826 149259276981043246)) (.seq (.w4 146439450558140842 189757933581046182 62280824827219374 94652331605984982) (.w4 281545545305493350 253542757833310418 173326074685362134 74806169170282714)))) (.seq (.seq (.seq (.w4 37229496063694958 68618139259700246 138138992471641918 115761285162668482) (.w4 158967462257692742 226627414470623958 141093818302663858 140950207380784098)) (.seq (.w4 60307287273969190 4855445496202730 37647692863963262 142075274179973094) (.w4 150804816675279022 234966088103432890 159710886638194834 183596294965368737))) (.seq (.seq (.w4 146579367633425958 156578356523244910 63827786154709514 42152635676067602) (.w4 138987093932180650 211886772105973498 214835988720192058 494284369498022)) (.seq (.w4 130677530405312418 64811595593223234 147003779092122842 162487011752877950) (.seq (.w4 63685661350236442 146439317346258410 145601021411004838 205125226628421539) (.w4 70383803244330 143764282858341986 134905509167174754 212869645404411398)))))) (.seq (.seq (.seq (.seq (.w4 150382591325045806 159952371166810298 118432759115878826 156576247666510970) (.w4 25687969680265566 146727488253922466 109287360700945486 64391225650251542)) (.seq (.w4 149256596939147042 158967462143397870 295623537680912454 41024988631701411) (.w4 33426276646979162 143767774750512226 185993522447847162 113792755606685922))) (.seq (.seq (.w4 146719615706140754 159668765848835150 156434496604149010 183456017020686858) (.w4 71567961425517758 130678372269623482 64248606966875926 147145513125482978)) (.seq (.w4 145597486664457582 168678224286912430 183494920862109694 296186380087795685) (.w4 493884907652294 143206779071570150 64391655229558702 64530112052266786)))) (.seq (.seq (.seq (.w4 142360348342424034 129135060748308374 34977696251973598 199500223860507206) (.w4 18794216434114530 211735483712690 59892367663890434 150382587157873990)) (.seq (.w4 144049966990430394 152352546912014374 230323924242338030 161079018393767854) (.w4 142360348361429530 72156722602194 147004603963347358 143208819184305478))) (.seq (.seq (.w4 20200165516972106 212869670966592218 144049966990037162 146444381309702182) (.w4 64391225656939022 183456291940796194 212909657220911086 219484599314613881)) (.seq (.w4 20200165485125286 150522963625181914 121950606710509758 287180933236326982) (.seq (.w4 188799957147911366 42293193705849366 70375205831830 47219255113221818) (.w4 150382587088539718 144049966990430394 139404697983324198 125331696351517070))))))) (.seq (.seq (.seq (.seq (.seq (.w4 163049295909553958 295623438783419486 147006845811464099 62418955191783494) (.w4 41448987790180935 15693147126825734 219625323920825546 150527168573934142)) (.seq (.w4 125333757934899394 163049295909553958 276096180992544750 289854829557258753) (.w4 60587495187480870 149957234817697650 289893063375786154 146860499212764289))) (.seq (.seq (.w4 137432590603587542 209209749110986454 146719615711907910 150526352463699622) (.w4 141237098408382698 118433686831435842 20479273858436194 161076016135212522)) (.seq (.w4 142360348404945434 143204824817405990 248162986226159630 248230892653708722) (.w4 27233968919479057 15129758915041230 219627321079042038 47225001654685098)))) (.seq (.seq (.seq (.w4 147003500106158150 95213152287267758 129128928434391846 37651708528758758) (.w4 212869696746882082 101264447637881414 161076016135211542 163051404893163586)) (.seq (.w4 150945549899469326 168678224286912430 138142265239605246 150519566416909407) (.w4 20517013813792962 212904997062385297 32721730400359477 36804680769929222))) (.seq (.seq (.w4 150945558458863782 79033335197176506 184577222437935203 25549688889737346) (.w4 249323163050246574 141234658870495278 229898902871412718 47221943648718890)) (.seq (.w4 147288277829617390 136170518769373614 71248833717801658 20203348036488222) (.seq (.w4 58625683153424326 280700922676315286 212865930061349258 229899276540773350) (.w4 147286297869357098 229336206232457646 295624241866805022 125893014147340195)))))) (.seq (.seq (.seq (.seq (.w4 190453486283856730 494009332471814 142074956227485922 149960361668051390) (.w4 159248962904723498 121108764324204610 58898777404051538 142075274209334662)) (.seq (.w4 147286297936072702 136170518769373614 276341415111595983 219483933523250266) (.w4 34973710585104970 147004002421116894 141231510584235938 144049966982565870))) (.seq (.seq (.w4 158263749056204838 183455471665614914 111259831994781770 135182178194753310) (.w4 77400878979018 47507468767133850 143204640054382550 90004374857779458)) (.seq (.w4 71286323304275770 229898902878884010 159248962904723498 146582249716518978) (.seq (.w4 230501843195988554 56648572111095045 57077815432257258 18648359352206610) (.w4 70383777153030 58618969988990598 135604867281916318 109145764280342622))))) (.seq (.seq (.seq (.w4 147001378238830998 149819624138282954 150523333108502698 142360348322107578) (.w4 158263748952133462 229336206336790618 146582571740106526 295765386459848914)) (.seq (.w4 140813489967400378 20760362495320066 41728667445035538 4433370477822886) (.w4 305761232458678286 212872484278698710 150945545573437606 275920284903477946))) (.seq (.seq (.w4 148271460354559830 229336206336790618 212909657259183902 177126691244148293) (.w4 175149009155332146 37233473112445710 60026374933124222 56226187834888598)) (.seq (.w4 60869464094736974 7389991638861410 211129855180970 5137062206832642) (.seq (.w4 190356491763384450 150101103463040246 150664074891956398 141093852677607614) (.w4 168675780365583066 55949105776271570 261332650 0))))))))
def a7 : List (Nat × Nat) := [(1348,5530906074342143837502587435191241995471913025),(1134,209000975848761143664835399130095784203598449389715423475421159469),(2041,23203847604166730332314375410317209843072953090078),(143,5531102077483524851011162188551356724600512557),(2059,2832406995520292396453862388630540291051601949),(1763,42208100350341632417823111800548720685),(1303,628935201630908664138666238028),(145,93094815192619679895486469),(1771,345752475027050287546662753343419399241738),(1560,40213224070152020253444626522473324574),(1523,277698992730406329615086651916346712358944),(1522,42041744306580179814221298944737165451),(1512,5152313932807662351896292782637132),(1957,23202620939297756772531134125196564491046966329349),(1993,212356802142758537563128582086622575804421)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 51303176077385509 143207543536949346 36804002257769598 18649557656471214) (.w4 150664070596591858 142360348322107582 52288501809877034 275497969382131434)) (.seq (.w4 159248962781258226 158266321698230338 280604389115891486 142924891585190401) (.w4 143200980869120018 199496001811584126 143486179517993126 158263748927885262))) (.seq (.seq (.w4 144049653455458414 146442216526389746 20099298168346998 277047584895207385) (.w4 146543497238350070 66359987077713290 138979341377802206 41311286953181754)) (.seq (.w4 280560185193333322 62285669670260678 168678224284811994 145599947661316094) (.w4 146442216526385554 124455687296063862 280706098239836070 150664070596724402)))) (.seq (.seq (.seq (.w4 246752836793733310 146860975826866102 46380598324432782 158400045300909206) (.w4 143204747395138606 149678792336279810 70866339913994406 213854253600673258)) (.seq (.w4 92680014932676650 142919986852204618 29629662155870206 79448882847353142) (.w4 279302408439533414 25127274654925846 18794371194619030 211121264984358))) (.seq (.seq (.w4 60167125312014002 275357382329438118 34981849392416494 246366413075189570) (.w4 150804816675277386 164455970787758778 146442216526385726 280564660666571126)) (.seq (.w4 64391225656938534 118995494250941758 141234899390896062 182017341656731630) (.seq (.w4 184577815173996758 51870528608210850 70375203996238 4574236837610658) (.w4 296190172469854334 281268206271406578 147989994014971810 229336206336790618)))))) (.seq (.seq (.seq (.seq (.w4 138139443437443462 150945545573437606 275920284903477946 126034832998244562) (.w4 141234310876962386 118263237818519502 80018511451588382 145172993685002190)) (.seq (.w4 22311378134434298 160796907682858722 60028909049286546 237362529556828886) (.w4 150804816556656306 37510885139746734 158263748952134198 147283093833450970))) (.seq (.seq (.w4 136170518769373614 214453143914873510 23860714492597233 280564664043278446) (.w4 141794924393730118 301925660018021050 233842593382992070 634317285556582)) (.seq (.w4 60026387823788038 149956861275086630 145594076452819130 43000450259947922) (.seq (.w4 229336206336790618 303052212749405982 142083709521299178 41308031480831982) (.w4 214413565660955210 159248962895152326 136170536026443842 145456598726415034))))) (.seq (.seq (.seq (.w4 237782267091980286 34977601758894582 287602686284599326 146443118499005638) (.w4 42433067862918294 75331586949710 145592938146496530 60589346367145650)) (.seq (.w4 62277938739748742 23859606474002598 184476101745381374 268320937252298397) (.w4 152494044566985106 135186429074313450 158971082804629574 145175080969506858))) (.seq (.seq (.w4 35115023431962706 142360348322107246 135186253070176254 146441701126770770) (.w4 258789146420777382 137430563438530517 280706630854709138 71633665204146)) (.seq (.w4 61581342307188742 150101107751722170 150804816675410098 110553736108901418) (.seq (.w4 158967462257692742 72696695076266194 184866815166842958 216790685255302) (.w4 143209106875026666 14003773094170582 150804816674885442 118435069795831726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 111536420234135738 143486785028425518 168675758969786318 283238475294482831) (.w4 70383821201194 302239844397679778 150101107758139094 168675024424865970)) (.seq (.w4 159110836855968166 142360348329578582 113790229240324306 292390754330942670) (.w4 258894506408480850 63828438956575778 110551257814992678 147145513125482978))) (.seq (.seq (.w4 145597486664457582 145456538708283310 280702765251599547 150097972350621394) (.w4 303052221592441010 51863025207674054 211108399350966 259485472208520882)) (.seq (.w4 147005376985632837 169660874146514646 64248628492049614 230321368756979162) (.w4 162627143667093370 141234671762346550 37510936678305774 168679508485148710)))) (.seq (.seq (.seq (.w4 147006601120745491 142928271847393526 140246365551271846 232854652126957730) (.w4 146582945424019882 64248628492049774 142360524421272034 4863404202459802)) (.seq (.w4 283278401399623722 282534878266200029 147005913794939126 141794898834954958) (.w4 283236018584489894 61151699506237382 21040969669739866 774058450157706))) (.seq (.seq (.w4 64389348690690066 32863210731668382 161075041177503506 232854643533873658) (.w4 159111820291805270 145600828139966886 184440956274280466 144327022340282318)) (.seq (.w4 144053239750530142 150804816675279018 168678224286912706 60447744716808402) (.seq (.w4 145176940737527934 102953666899808222 264523692313611162 141093934396804866) (.w4 159110836757664194 146445446341135430 64248628498469286 143486424328114658)))))) (.seq (.seq (.seq (.seq (.w4 284474271834116046 58617170396778402 280706282791438010 150382587027195606) (.w4 295624241949118646 145171275595290127 264524731606568870 146441830027169538)) (.seq (.w4 159111820293642714 150804816674230694 137997451825451202 295623400152171562) (.w4 135181830167238159 30752392285753270 268148744514110130 93386286989281562))) (.seq (.seq (.w4 296188132492251070 268179671392781510 42433613487866438 211121264984850) (.w4 60309838507477330 64953681679550146 65096266007381782 52708150100952882)) (.seq (.w4 163051404815045090 150665543766315534 37510885139747006 126038754317537978) (.seq (.w4 146582580352191378 141794924393334498 62035195643498414 294466345509262885) (.w4 228208524069375430 109144626012425706 84937674884843302 144856747594025322))))) (.seq (.seq (.seq (.w4 137575127649026858 81982273547602262 24281552644671330 62003198133338814) (.w4 27656177061528134 60728232667840522 147286959203354290 164456769665828314)) (.seq (.w4 158266304440373314 150804816720236318 275920224771313858 167375845271077930) (.w4 267755758157498694 163049386197190498 268037236545393214 81987758356630906))) (.seq (.seq (.w4 24700170220539894 142360348322107226 146965864299302738 30752217231724278) (.w4 268177322156953566 84656161406262326 64953681705766378 64811599869970198)) (.seq (.w4 161077759891801874 138982614243940750 254070464445354522 268072434876222842) (.seq (.w4 22307246268552577 178530999516467174 66506643072813018 40747838735322870) (.w4 61995604542431458 125538482 0 0))))))))
def a8 : List (Nat × Nat) := [(136,329430719794079732076526677178069480996880),(1125,699702963413823327193735663431338536190014),(1998,42207735455155904380486856838103326796),(2153,272406370524205478336515213287515990483915808795000837),(1993,5152237179616834936396636714672173),(1523,628935202258106970943624470604),(1310,4138086980108928469324581053235247),(1462,23112693358530025702400458271450737864099998285948),(2145,4888565846006163765297537759060029),(1838,2832522706314471773515397466352105184855187501),(2147,31904048049613173113476660441897082909),(1843,4270854070957387672499446713302428882190065709),(516,42207126975440154483828253444679368751),(1960,9371864818337845239884),(2007,344405803145081363111865843613044155359279),(1303,1257823553696494518715255840956),(2012,792320315233275877971408052265),(1905,82420736525230972036663562480567787682),(1411,345766931923086427580177287620532309033007),(440,5152237179618753659018221309231169),(1940,792320315011914949086893441029),(881,42207877432016478636211336454202687535),(1902,181107914981741305941112454882359034737276580139196456),(172,2687517500235014509629324521698579386605117487),(1904,737772385520097306217882891191109989531787),(957,161929645136772409631054312875497779227470187653667620956618493467219067661256446199971544280197786498041007873015813)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137997486183091957 138982485390991010 23433365341015494 633703153860622) (.w4 60306015946213062 212401341010018 146438965256980154 168675024542962190)) (.seq (.w4 134800351180951742 134760558204617473 42438114575716470 169660891195966226) (.w4 162626422096070106 150945558458863798 134795115643077674 51405204192566621))) (.seq (.seq (.w4 58625279295164322 280700922715375038 27377927635796970 158971082804629574) (.w4 124064337390932010 150382587029950378 142360348331020470 168675024659615570)) (.seq (.w4 141940621553410258 142926055734448102 149964051165024286 211370505605102) (.w4 61009720541120186 283942326051999810 296186380150703850 37515295994216462)))) (.seq (.seq (.seq (.w4 42999900595488210 29766469734990530 22170352762164138 295198567651152334) (.w4 159245780224515466 16678107618546934 42293163634656806 70383928018070)) (.seq (.w4 283946449125838890 24842067266576346 150241849517477962 137997709530173618) (.w4 37510756286799522 295165484815946426 41312214582107530 71672315315762))) (.seq (.seq (.w4 286902413122142222 150101008857499370 137997709530173618 268711170508915754) (.w4 268777543777196618 111256603244435689 125189824915113774 112767157164380726)) (.seq (.w4 157560422204247202 113089098246330602 149959429591993434 6370058348335022) (.seq (.w4 60024764311737118 296182978610397198 147286134723514482 137432590611061126) (.w4 203582946878101906 143765030189337890 40750192467970642 135186558937662142)))))) (.seq (.seq (.seq (.seq (.w4 150804816674753934 37510885139746734 159248722392060470 168678842764953050) (.w4 51411058382409798 175433554929323938 142077344280027518 58762413389324018)) (.seq (.w4 42715419001427190 60024553872359562 219203124264116454 146582464499093418) (.w4 47222334387589574 162626422096070106 150664074891956394 137997451825451198))) (.seq (.seq (.w4 266103686199837738 60028677115812225 635056068695138 150660943765635074) (.w4 158264221402730686 142360348329578582 146445446341135430 3701049690231206)) (.seq (.w4 3769063605993858 80721631881007069 176983694641532362 492729389091422) (.w4 183593795222306822 137997417546059534 63685661397029314 161076016135212522)))) (.seq (.seq (.seq (.w4 110553602944864658 158967462257692742 149256485252569778 58441357205245994) (.w4 51862840396160390 219788563645738 60032443727286626 47780491244539302)) (.seq (.w4 149819375001213014 150523333108371622 137997486192005306 265083339409261610) (.w4 266068665027465282 50314658387300266 225813542970661930 145175055136001186))) (.seq (.seq (.w4 183881111471067102 122938437455907694 147008928759484162 149960099650279510) (.w4 159110836740624574 149256596936528354 158967462143397870 266068665126293574)) (.seq (.w4 62285002824196306 266068665083564106 168678481991634374 295202088514985634) (.seq (.w4 211121313220146 36811608552179394 156573928449708062 140952367957873734) (.w4 150804816675279018 159812286501425070 265083532673749058 258888570542165634))))))) (.seq (.seq (.seq (.seq (.seq (.w4 161075998954818594 143486424328114578 147002207239999438 6975437191419051) (.w4 211321674663792630 139404792390819726 158967462159651254 90848211496276038)) (.seq (.w4 64952912883812134 147145873916233522 62280683090284690 138986341243392074) (.w4 183592300645778322 55802429218824422 32723049012991202 150945558458601642))) (.seq (.seq (.w4 159108560493285202 142360348329578582 265083532673749058 146724511841584874) (.w4 36811273603846150 264560315471826974 282394106239844549 264516115810557874)) (.seq (.w4 150664057707234326 159530824429146302 70866181064301934 83951872516491798) (.w4 158264221305997110 142360348329578582 144330771985139434 295624242065640902)))) (.seq (.seq (.seq (.w4 209491262825075883 147005986953694062 158967462267785134 64391389046575174) (.w4 63827786252355362 147145873916233490 139404826709004434 142078796104504491)) (.seq (.w4 47781526463389658 494043701772426 281124921898762242 154885082844169194) (.w4 149679032722986118 150241849541595298 141234671762346166 232855042978287506))) (.seq (.seq (.w4 146582945424019882 64248628484578670 149256596936528354 184902897038200814) (.w4 90848211334791365 64952912883812134 147145873916233522 7006034538729618)) (.seq (.w4 177263163874021365 145171782377608626 17527557776023270 16396400629580962) (.seq (.w4 211129855311882 5137066505732098 26388693535096962 150096744064163674) (.w4 159952560133312686 159110836757926326 161076016135211482 143486424328114578)))))) (.seq (.seq (.seq (.seq (.w4 292426338145734606 220051380374673677 181766660375908382 281975415695680006) (.w4 141234676049321846 265083927811657594 67485973014190554 64248628454951006)) (.seq (.w4 161076024725408866 143486424328114578 146441726826844110 295619242601157030) (.w4 110692476544393735 188104408527872518 70388123502278 47922585811747746))) (.seq (.seq (.w4 285487453546151942 149960366107594726 139268165151428794 265083532673749058) (.w4 158264221305472806 142360348329578582 186130969921259242 124064500610830226)) (.seq (.w4 138705699587461818 142078735839855754 26395642980536310 41314551121904358) (.seq (.w4 137430172411430450 283523575235806898 140953621962235866 141234671762350198) (.w4 146441606760828754 88743076115452326 63827034451805990 64811595626383122))))) (.seq (.seq (.seq (.w4 149256596936528354 141513445196894190 146723111718687878 184899022960660486) (.w4 143765047333821813 68610992480911374 59606748120679758 184862936564565038)) (.seq (.w4 149960365971936426 124064500731155130 158967462257692562 161076016135211542) (.w4 143486424328114578 37648735376084942 56928316231851846 248335625508820066))) (.seq (.seq (.w4 141092134645337518 146580037654221994 265083549855584322 149256936239599482) (.w4 150664070596595874 168678224286912702 140248693294177954 125896119541470379)) (.seq (.w4 7395368053083466 304771383983276902 137432590605288162 77621060731342662) (.seq (.w4 268462538000500902 109144097705494722 68471062408010642 268881774183125082) (.w4 262377386 0 0 0))))))))
def a9 : List (Nat × Nat) := [(194,5132046384832523394758251734253641),(1909,42041744306577156614102436696380547168),(289,10080984043823663033881451358732384),(392,90060328755861123308874962604683051123),(1890,5152237179618458249885569253908527),(1557,5152328788088059732736883670130735),(881,76774316582786189763289135),(49,2654066378116923325228844207962716094876598303),(2177,216409763088682808847308669337032454722357165647603901843284279326),(1322,628935201446184476986963468353),(1764,169258544055657782742196386),(2001,3673304919551693019891415828636405790839370470918367877376778096037066359386847559686)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143486179517865797 146442216523632590 217905413930291726 142637459509018834) (.w4 143765777581285602 189364667918779590 68471062294630514 161078391406268506)) (.seq (.w4 91270247694275938 163048724752697322 143205357372641710 10773541250827599) (.w4 492600544527550 58618969988988930 113790745461464886 109990863412858766))) (.seq (.seq (.w4 149819624178782298 150523328813404326 145597894674682286 145174660004382798) (.w4 20484972407922898 286612034622259986 102956364020256850 100425189587881838)) (.seq (.w4 64389563532907874 142927498772023074 213857174188133974 113649149058291946) (.w4 146720289853475946 37229496063696710 150804464382182490 144330638801440686)))) (.seq (.seq (.seq (.w4 162626636856365594 47824583380897834 142075300011383085 64396156279395682) (.w4 226378210808762334 150804816685243866 159249443926249454 295623537585492034)) (.seq (.w4 271976272272854323 142076936362992010 211254463635186 286902413122404366) (.w4 141234671762343658 146582996957859790 146438806318548286 215016214150058510))) (.seq (.seq (.w4 61577137286747477 278730743864565990 109144097799868358 142360348322110354) (.w4 143201835499589522 168678842764952902 4863949663276631 296327143271897186)) (.seq (.w4 129131123127424990 118859824882323566 160093366345991502 47222330198132038) (.seq (.w4 145597894674682286 143486179508556970 144334714748866510 43001110735457734) (.w4 146970932256638198 142928138825434090 142081196865688930 70504090244386)))))) (.seq (.seq (.seq (.seq (.w4 150382586948296490 146582438615125934 146442216526385126 192146764326310414) (.w4 79735892941046918 74529096533739678 163049347521907674 72552582709708698)) (.seq (.w4 143486274098498590 140809426098687918 150098109786031738 265681795840413874) (.w4 145179285582186166 118857295271757526 150382587040043082 144330505656405934))) (.seq (.seq (.w4 286581619012735046 142074629996478870 70869891878551554 146723193209685738) (.w4 161082261168523042 150382587023659482 163048784881192942 146583057093169582)) (.seq (.w4 140813613579215058 203436664389701622 150804812372050922 137013606944051062) (.w4 147003779111131962 280001663591585430 70866859585380798 161076016135211482)))) (.seq (.seq (.seq (.w4 149960361754696082 163048724752699310 74947141903159366 109990708750130966) (.w4 118577860351170194 64672511650499674 66500621535086366 142080028623314382)) (.seq (.w4 58622925736056098 27515439585756454 280700922676314402 141234658876917482) (.w4 164175286083457006 146582537417199682 233840887323795666 35255769485738342))) (.seq (.seq (.w4 2330275308830738 142074496698615494 61578194072179586 136166850867824618) (.w4 146727037376728370 149960267200798154 143486179517993130 275920057293148110)) (.seq (.w4 146443036843511814 160836786532454926 88317187110931249 138979332854712430) (.seq (.w4 182048260024635422 269730000013821798 150945532688142302 146721634119782226) (.w4 185247968670191502 188204465209018438 137151940270162874 207240115707381806))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44543876950856990 81841256976945094 89159374346062666 146727037376728094) (.w4 139264089220648878 62421360466923586 147849234836684926 138564949111443566)) (.seq (.w4 281404885179242978 170652994460911170 45951586939376950 150945541278208198) (.w4 41307266876903286 141089841081419198 277604831249630670 49614248888042874))) (.seq (.seq (.w4 150098436410376194 277648901773136050 239469752279570665 102810687367613530) (.w4 181764624567174942 121958016646188982 3167016800817118 43703326030891566)) (.seq (.w4 141090927697925410 6126584227632182 170081355650236774 188800665656557814) (.w4 42291621693685778 60589346367144062 62425642561503234 149960365985042326)))) (.seq (.seq (.seq (.w4 141234676057051306 137998254983286766 186129114498014882 146442216541065454) (.w4 160836786532454926 147993661915729861 70585612258840682 63824586300000026)) (.seq (.w4 117026788537861918 62417499376918314 143486458690604950 163049347546419150) (.w4 137293863185748034 67914124306129106 111259510897711338 64109561695242066))) (.seq (.seq (.w4 91692511794104282 44689397950288410 147992484961519054 20445688376004698) (.w4 62001999843361714 8523184383525194 4573970519228762 150382587029946494)) (.seq (.w4 147285937072575162 295624057261461934 138981995716838323 138843079388106834) (.seq (.w4 170081639087806966 211125590360310 160234808132044486 109144643112342814) (.w4 116886961668037522 149819211872274278 150945558458863782 137998254984335278)))))) (.seq (.seq (.seq (.seq (.w4 186129114498014882 13585529293443502 162626636840370242 147986759819101107) (.w4 44692719076311042 62277934444774126 2323184568045642 150100893038874566)) (.seq (.w4 141234671762346162 146442504284606446 117027694911492622 124064500647530970) (.w4 226764295221354146 52292732239414518 20444803604877498 27656808529593306))) (.seq (.seq (.w4 4573970519236394 168678469106204798 40181176801796306 130542194903844578) (.w4 192183579532791270 145172611361083474 58763091894804530 211108405773218)) (.seq (.w4 160234808132044466 89158257759688234 91838789758815262 2324850901589466) (.seq (.w4 149960365962500370 141234676057444538 137998254983286766 146442216540934150) (.w4 295619487415472654 198091371554702299 65938908665288938 67907996412218682))))) (.seq (.seq (.seq (.w4 199675961033039310 46374791435850997 10204307610338482 146720732394881026) (.w4 34696126835006938 150100102732776370 142360348322107570 124064500731155130)) (.seq (.w4 295624001426101418 192748999264734463 171352245197800730 79447602860459454) (.w4 223983714998095682 44404840353568094 146580059127612878 268882512763228234))) (.seq (.seq (.w4 68052668245414370 141234658877051050 164455966491217902 162626636859904566) (.w4 188765173365411882 70383815958754 26388741037033154 146579994693803994)) (.seq (.w4 230325105336586314 150804816675279018 146441701126770606 33288751901118990) (.seq (.w4 170229123152453842 257624454285558898 155171514139741670 150804816675407946) (.w4 164033887171186882 148130722778910694 162626636856365146 7323))))))))
def a10 : List (Nat × Nat) := [(339,20554842435382018597626767566850220399601385848862),(1322,76774316582786191038447681),(1352,82211198993881930041270277),(844,42041744306577157388991797379653058656),(1887,10466347315954300202077426700222508),(523,956079461699997723433906160785891144710455428806602626761419833948945776824778762),(758,311325975591235276349568488203447129239878605771898910),(1972,1772734160902356264135306195742269634251684624327240782269121736974341),(1142,5152281746366456207811549617201214),(1286,40213710912359319461855712751998091409),(830,280415768255430836835532909301262822137873),(624,172882552340384050316160337383933513678860),(1418,4908895306096205097470559968698507),(831,5152237170247143149906612252557343),(236,20371953984536114171352235209007079718158921637950),(2038,20371953984536114171334904048457084394310333898814),(1830,159469123818857135887418084411891047810019710012037939561838244045398785277282639120148786057547773504087354524287005)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 280700922725211289 137151485008482474 117136637970419086 224412052057165362) (.w4 143771842084674714 73680986473301274 15135093505463610 142360554485515506)) (.seq (.w4 49614481017474846 170081518848378274 149820418677342214 77337970841555110) (.w4 146726410181872458 280700922676319522 33288751905575082 117027591963873370))) (.seq (.seq (.w4 159249615765705178 144330737603514434 141234448540700102 125333168387236050) (.w4 116041458825365286 190351930576017210 150105097643294846 142360348322107570)) (.seq (.w4 147282797455937770 160796151844642778 275919632068711594 162626636856365754) (.w4 192150612617007146 147004784163363402 62418955191783494 117027591963873214)))) (.seq (.seq (.seq (.w4 168678224284815834 145596717851680418 60870671246987739 137575282232460002) (.w4 66219747964030886 68472118964324898 91838789758817834 150664066293374426)) (.seq (.w4 142360348322107582 186129114498014882 162626636856365594 144890440539770922) (.w4 160793729483080738 44407149819826874 3173622242675938 226521323340764714))) (.seq (.seq (.w4 44126964435457314 43418810093338762 60589346310520846 117027699119556270) (.w4 150804816675279014 275920190413672366 159250148283846662 39199833802084418)) (.seq (.w4 168678786829062118 43701066753934427 147569065694793670 3307479193818358) (.seq (.w4 211121305355446 44404724184450754 168678469106075086 162626636856365062) (.w4 100803328173346858 137433123153316714 181624488311589022 91271364388522178)))))) (.seq (.seq (.seq (.seq (.w4 68471062371698666 146727037230979986 39196848784867422 37651708528758758) (.w4 160796826055410722 142360348322107434 144330544435499706 60135000147037638)) (.seq (.w4 71994445471650 184018593375127122 182472976321285454 91834585048096822) (.w4 150804816675278762 139404886862008238 146442341190144070 125328676912566694))) (.seq (.seq (.w4 158264221305472806 142360348329578582 82967762383708215 259035668952060266) (.w4 6966911663152354 282675615623742510 142076579804422270 183592850300538870)) (.seq (.w4 55802643966661018 60306028793233410 150661317439588038 139404886836449470) (.w4 265083532673749058 84655559958267870 64953999510013718 147145873916233522)))) (.seq (.seq (.seq (.w4 62280683090284690 186130235620266058 158581112779640262 90005994062020805) (.w4 144330604371714174 146582945424019322 64248628466359662 149256596936528354)) (.seq (.w4 306429629112455150 282397705470414058 159952366863581934 159108560493285814) (.w4 142360348329578582 265083532673749058 60306016044386026 4857292331877282))) (.seq (.seq (.w4 260056715744051214 90004374807452525 163330259788963966 64390173472002114) (.w4 64811595593221922 149256596936528354 143174142620274670 139120156226815902)) (.seq (.w4 140957526214510246 144330896506163610 64390173472002114 147145873916233506) (.seq (.w4 62280683090284690 186130235620266058 158581112779640262 17245721807098801) (.w4 39798393326862462 137430606407733205 195414523550863334 352760711152114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 4574112444121094 89865084850082706 144893614499366814 139120143293157286) (.w4 260016897101334190 138277380565438406 290134809805918618 64248628466354362)) (.seq (.w4 232855090210345030 159530820233007190 158264156970095018 144331974552391826) (.w4 150804816675016134 137998254983286766 161887083343453858 241302577877159714))) (.seq (.seq (.w4 174839300063825746 243551259601602830 156011279207830026 230571345469054378) (.w4 119564650487678034 88737758872276262 146580059129055030 64248606967271490)) (.seq (.w4 161078906718068078 147567412058461430 145456538708283310 43671239406456774) (.w4 212971703261921930 147004788482182542 143486196615022302 61471536974729042)))) (.seq (.seq (.seq (.w4 140953505944637201 109003712376669870 144333872879831526 67065890791555722) (.w4 163048853512062194 234965680220213486 226521456569684390 60307308919724406)) (.seq (.w4 70375226934494 150382582599450754 143486179518386362 145460614655709134) (.w4 295623339997859270 147986781366164235 67065889744719978 74773289311706))) (.seq (.seq (.w4 188806502526027722 159245909149290586 265083502612385858 275920993571508206) (.w4 213050394692227110 267194526167800217 90848108280483142 64389348750723546)) (.seq (.w4 146439317345601330 158967247399490018 146585844529566098 145456538708283310) (.seq (.w4 146690685745565638 144328134952290162 234681052535521282 142360348327744758) (.w4 159248254223195810 145597894674679102 70201844053122414 108161130004418517)))))) (.seq (.seq (.seq (.seq (.w4 138979453143548738 144608394337784570 218586191954706 108581555745394678) (.w4 64389348752687850 268880932214739018 143486475870867938 124064535090892750)) (.seq (.w4 47222403191607154 265083502612385858 145136719269008058 157419302605882422) (.w4 123926778229232842 275920993523534654 243163441196634150 170926579430527817))) (.seq (.seq (.w4 245103310439649302 49335909284514158 136445065830666214 50174308526523610) (.w4 634643720766694 61014088511324174 62136402176706242 149678796417992562)) (.seq (.w4 150945549868667046 140389430783581858 44548562626744154 265083502612385858) (.seq (.w4 243160378834751586 200201098094645009 144330638801440170 13728228494903842) (.w4 45956018189993202 43701199898218462 50181021560409966 633320885519590))))) (.seq (.seq (.seq (.w4 61011541595717646 140950430742808258 286475643704379226 213854253600673258) (.w4 91270788843900330 248334629033151514 144327477798309802 150804816675279014)) (.seq (.w4 137997451825450926 213010408560726054 44544856177840366 147991793478340706) (.w4 162626636773396586 124067133536014378 142081927092706978 66641157343446095))) (.seq (.seq (.w4 228494706264181770 146723025659431762 190211145905934326 38211407079736006) (.w4 207240321768554566 44545556243353710 138279545295540290 230606464439488554)) (.seq (.w4 142360348322110218 124064535090893498 68478049334955974 146723236349807562) (.seq (.w4 226518321143940570 495744493225190 3457150306160598 137439445259190694) (.w4 143486179517993126 3248078 0 0))))))))
def a11 : List (Nat × Nat) := [(2079,323982712192758401452875816903770993336366),(282,10465904114377366678963253080629259),(881,9371864817234642305089),(1898,1000552671659722754719368075652182939080671792170330090002195515569029155828875360),(162,55499447314863772624923688360701452305),(436,2746552315221576509024083698142735450168836018957145702464),(867,10035546733489074348037),(498,76774316582786191172665348),(874,28022459648334050948433185065736971692008209707706403306979333),(1472,82210534757946497666482184),(1730,76774316582802135299227711),(24,694302557506315162748650793362566795978429754739364489495503410642949)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 47221930619637797 145597894674679026 72413798227615086 147008413380710254) (.w4 49613789491044302 280704560509552422 82827767903229886 109144643182856738)) (.seq (.w4 141097537842513818 143486179517993130 163049033985232846 145597894674679102) (.w4 142074599849270638 145456598803089962 109991596750643410 63826467689404734))) (.seq (.seq (.w4 238904238049134382 152493718008832442 250340048050130750 144612191030287089) (.w4 234825715818498262 288025151929389014 150101017699226354 150664074891956398)) (.seq (.w4 164315516761608386 91553926162616362 140387150157122506 31881470456467446) (.w4 142927150962776414 191055416241227034 28781617557475110 296182231121600530)))) (.seq (.seq (.seq (.w4 51866954942449202 352687712436470 211121265508354 60870825638168254) (.w4 52286023533790906 149819460920348746 150804803790114982 142360348322107586)) (.seq (.w4 140393077210812242 44544856163422302 265083502612385858 142076635539115838) (.w4 295624242065640902 4435075627782239 2464514688619122 275920993442140254))) (.seq (.seq (.w4 44545556332481990 265083502612385858 135745710937182150 140950190217302090) (.w4 143200813163025174 146438797636730978 147567768541532686 168681969430106154)) (.seq (.w4 3487588721823782 110555832120972353 103657320000294675 138001012444437218) (.seq (.w4 64248628444596698 149256596936528354 142639925016564219 11897920555912982) (.w4 70392377837158 161078528635240594 143486424328114578 143205245703491534)))))) (.seq (.seq (.seq (.seq (.w4 142922082738933855 159948278166654754 64248628453380534 142360460007117282) (.w4 149259268391108662 4055224517201902 141801096261079121 158967462143397870)) (.seq (.w4 1904455074746995 159110892575985638 139405440899551530 161075998954818594) (.w4 143486424328114578 142888235380051918 147426713099639690 123642026152759922))) (.seq (.seq (.w4 154604831943891730 8097347085603338 105767437416992798 142078804579655082) (.w4 159110892573495366 90848756858294338 125329033445705598 63827786071082790)) (.seq (.w4 64811595626383122 149256596936528354 295623464552173550 146719594179103679) (.w4 139404955649251402 182470708602540514 158967462142349262 144575800903405970)))) (.seq (.seq (.seq (.w4 105204384343329410 194714736943628438 32581044479662974 4573970519228762) (.w4 225821303744823422 142641806159450194 81559854920834402 162486131246042946)) (.seq (.w4 158967462140645446 64248628451937086 161075998954818594 1904300589257106) (.w4 149259268391112678 81601580600987630 166140607207114409 3874758437307858))) (.seq (.seq (.w4 161922640157411930 144328783387237090 150663851415374782 137998254982238398) (.w4 243550559503851170 159110892592239042 64390109047492674 147145873916233506)) (.seq (.w4 124064569430184082 295623438783414370 236231115006057227 118434245252550462) (.seq (.w4 64953058937472894 63685691373192982 147145959801947938 149256936239599482) (.w4 141230174927789106 145460614631198702 215122874140298694 81420826862490798))))))) (.seq (.seq (.seq (.seq (.seq (.w4 78605501527428170 63827880560363302 186303335567001362 183596406639367985) (.w4 59463347866245754 33143697835753778 32162929304994730 138981420206064706)) (.seq (.w4 150526154986819614 137997417472659646 158967462140645446 161076016135212326) (.w4 7674537611825554 159108109443865102 56900494738132958 140250510192346806))) (.seq (.seq (.w4 241440738418167574 143207758268275806 183312663916385454 93102158686785706) (.w4 90848211352488202 146444540103168626 76921290302362022 88736929940180002)) (.seq (.w4 158264221305472806 142360348329578582 252664661708181370 135886475399727890) (.w4 177968157032383162 32723169050172698 60306020203167746 38915747390228162)))) (.seq (.seq (.seq (.w4 186270470547375570 109287730168664030 146721539688433802 63690896873555734) (.w4 147145959801947938 149256936239599482 150382479752628490 142360348331020474)) (.seq (.w4 145452299528639162 218606189507841478 286474965268765758 125330257565391938) (.w4 70864780797216862 230318860459116326 141234646002243982 152353337080613462))) (.seq (.seq (.w4 75405123912536590 204179100979369641 273953700970432473 66504693231061890) (.w4 194856286174906462 26816412155842634 492600554095258 60589346367143942)) (.seq (.w4 137290607670132822 142360348322107570 3450909712781138 140394065033367590) (.seq (.w4 47222398833201250 145597894674679258 237394106175135086 67767057060270561) (.w4 303787360013191130 79873500447969066 141801500067799471 121393048262739382)))))) (.seq (.seq (.seq (.seq (.w4 58759484264484938 60589346310520846 64390731949346282 64248649991786278) (.w4 161081080054488462 137997709529911466 164453896321829462 146438797747098166)) (.seq (.w4 142921356975870478 145600175299305902 145452299615411566 143486213994646982) (.w4 74670339948777390 111259510956690486 179090612212927802 143202832062285702))) (.seq (.seq (.w4 142360348322110042 145452299528638250 145597937744940486 304176141417520494) (.w4 247776472249730914 137291857347944878 163049386197192490 179792160711285635)) (.seq (.w4 142928194463534902 271555030511194194 224410402788415726 65938908697401278) (.seq (.w4 64109256775503162 268458788475701226 47221947934115722 143205542071308354) (.w4 147570500137327490 186274155544774602 275919632069754978 67945332636848078))))) (.seq (.seq (.seq (.w4 292805854247067845 51862582702179730 492600669708734 60870825746300934) (.w4 67063309495371450 146720796606661870 67910753971930914 237358178830979046)) (.seq (.w4 162627143650575678 265081200494055522 3452236903944086 275920057251598374) (.w4 143486179517993130 31850278254612430 142918925874955170 52711573187007206))) (.seq (.seq (.w4 144328457104065598 85922850188496926 150664397088818978 142360348331151550) (.w4 47222403319795534 139263999160029254 8273475110637634 71149326626917701)) (.seq (.w4 141230321075947918 1161336865230830 43417560294298282 136306089332113414) (.seq (.w4 52425902194753754 150663885993483462 275920052998181054 147145959725401894) (.w4 259212290889813998 0 0 0))))))))
def a12 : List (Nat × Nat) := [(1778,181105996760849114612196942002508770006635711684501514),(1180,4138089456290906453595461373231177),(748,310371417860689626738338358856377038135313),(535,1557195827593074487126948949865015179558725015841534795888),(1450,708140089444957887632819593230),(2155,40213224114721186324411734337965400094),(1760,329427230570603176073343490333587853680650),(1960,1144026466947588172),(58,628935202590233933213474906188),(1841,12756474644888169940657698888326424991197487490860579656130564)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140953991358519257 61156041531133718 31878052578002534 145175089403461862) (.w4 115764493434035218 150667386341757178 137856679984304318 234682603083079330)) (.seq (.w4 70863810128581034 112381283293793574 146444540103168626 168681969501278630) (.w4 63827786263105502 64390108971075346 147145873916233506 142360348326170770))) (.seq (.seq (.w4 264911391585534186 182752059108298642 270431844926032258 81418584917873266) (.w4 146580037813996618 147148206083477570 158264156969311598 143482120769441938)) (.seq (.w4 275920052998180814 227607955647303542 218783793801396910 139404972740645346) (.w4 253963282514776486 139264089220649030 55943865871602002 2886306224604866)))) (.seq (.seq (.seq (.w4 123783180138776434 87475545311613002 47219388055752170 163048849323132378) (.w4 227650977121243662 168678224286912518 157274394626821966 301079620404449666)) (.seq (.w4 218276794008338 263957400722539466 67063309587908282 125333929734768078) (.w4 143202359408788546 159245909095417626 146442272287164918 164034505664698326))) (.seq (.seq (.w4 140393734340940354 143486475871129786 144049026409238478 92398973762601194) (.w4 275922793110638622 264098382001971410 143204721707253990 218783879788957770)) (.seq (.w4 147148206069846498 149256957696217514 89724622271482122 157703302892163102) (.seq (.w4 142360348335870350 8237539097517730 113934097690370258 245940897815927530) (.w4 221879228220639126 67487239962823802 64389348791355358 64248607049321690)))))) (.seq (.seq (.seq (.seq (.w4 110695603229755658 147145513125482978 145597486664457582 143486179589953934) (.w4 8237311591518158 51299856148633927 62136913383723750 146719568246146286)) (.seq (.w4 145177915590640702 86628723855526298 148270579789273022 147283737981948014) (.w4 159245909101447142 287038576669954118 136168349888090154 150659732674124102))) (.seq (.seq (.w4 143486179518517438 139268165139370682 24002663383990507 145175115271962694) (.w4 275918489553144218 147286297763451282 136170518769373614 44128115389929775)) (.seq (.w4 60868970156590290 300303205090395834 146727634277962693 52715352764256890) (.w4 137856774506086470 142075854003576482 168680878579451198 119276986444090858)))) (.seq (.seq (.seq (.w4 123958921719650238 98591753936899069 144896775655985230 172337300198328030) (.w4 150804816693233326 64391225692066322 118995494290787646 213854249305443862)) (.seq (.w4 145173328564785070 146721655808395666 123924506059147122 159248962889652526) (.w4 287038580922716226 136168349810102134 178390965257994474 92536734823424014))) (.seq (.seq (.w4 47222081002737738 64391139808318138 143486179577105726 142081415949912446) (.w4 229336206336790618 145597181841051718 275916097303024018 28499511261827311)) (.seq (.w4 292949503715771174 138275353389634870 6122959177979650 633329439539674) (.seq (.w4 60870825638559758 85502454568784110 84657381093083538 226804988798240534) (.w4 146582954014740590 229336180686000194 150241424347568518 143486179518517434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142078744621814458 144298032625156330 25826091604052354 152528473029808202) (.w4 42432501029213429 60589346310520846 235527062359541447 152490930563780682)) (.seq (.w4 47219388055752170 146442272370266498 162627143667227022 143489959084757558) (.w4 142082914935181262 12141485136216298 7670328417648642 236658077492379702))) (.seq (.seq (.w4 143204799021125598 229761326578077506 206117046153581898 234684097738641178) (.w4 118435447752954282 162483391018765802 63685661350236498 143486424328114658)) (.seq (.w4 146585844520390606 149502549440401270 7670195427411150 142919054718081298) (.w4 80152467241242598 143486458690473794 8100464177422546 264802014733471718)))) (.seq (.seq (.seq (.w4 144330780482144642 241438376188645130 146442212312813510 64248628466356646) (.w4 253965352687047138 142360348320272454 157278955874619730 8240064496344738)) (.seq (.w4 144294326068384442 25826091604052354 157700506886149022 137857517508825486) (.w4 226798713872522914 234684630326907302 253965653331349650 295621969900671046))) (.seq (.seq (.w4 1344928207638299 7670328406901966 142918977651153170 137432603438157798) (.w4 143486424409640902 86731924531909034 103660575592221226 225813349591355390)) (.seq (.w4 295623301344464674 267615063741731527 144049223954534358 189929460365328758) (.seq (.w4 142082150517776274 147145912569892730 159108109443865102 259590332938559698) (.w4 146683689154576422 12741104467123162 234684016129940754 108583823568081322)))))) (.seq (.seq (.seq (.seq (.w4 84655594317874982 147145959724877590 139264218172559506 261886303168565230) (.w4 61298587354075141 248757996912054346 145175080987859706 1338721986347226)) (.seq (.w4 4433387649564694 67488773186460946 63685661350239422 156856709177085818) (.w4 177544548555363014 163187087050738786 64811595626385754 141234920866517538))) (.seq (.seq (.w4 88737333689126682 147145959725401894 143486424409640910 146582344228737450) (.w4 8237479049497206 107558684806684322 37932900037626610 212865287525474)) (.seq (.w4 32018790096109590 192038963729990610 215543941047194226 215682578302046238) (.w4 68616300983032790 80150057733790270 111538610772839642 118432995271707974)))) (.seq (.seq (.seq (.w4 63826433156779022 63685691373324070 161079035589363490 158967247399489602) (.w4 94228221898854546 149960043720415534 141234676057444538 137857517494931438)) (.seq (.w4 36807282397650594 494675207594214 26396944402944006 168678481991632618) (.w4 146581626740346918 142078864771977282 214136961307154735 8237582074582290))) (.seq (.seq (.w4 146440730476613986 35259226052071846 87334300961543694 214136493187205542) (.w4 137852805994451018 146578345513131682 87470747868794498 96618469806638886)) (.seq (.w4 63685661350239422 111539877768400762 163330835311036206 119564818005037122) (.seq (.w4 147145959725926198 141234448416313490 225114024840761286 258043329531285582) (.w4 177826302762356494 278175005345517574 275920993541887942 278205177313693734))))))))
def a13 : List (Nat × Nat) := [(2133,63640968759340657623402178937184436234),(880,345765768848659451302390860359824425697285),(1083,10060657056892325820649521675640849),(433,115758890335063853511344145),(569,37388675470903423607866186948938375210),(1201,1442532413618675844497623863705650848015933989315554680661764575682566),(9,10425500242487112090585588626980875),(58,1144026468491092044),(1521,1712160677826242424486893828547278473191076323015597608426225206394953),(1611,2832513178407386571997220463723557824900612125),(1976,50989145447068470561467679748938727935711495388278856505985565368431667162650295121339789214977939947716703442364672260790207734148396974097)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 125330347717107425 64248628463208634 258890039450994674 139402425748098082) (.w4 115761353875856966 177544703205642182 141232038867307618 161076033315605830)) (.seq (.w4 143486849531842646 142360820773360162 211322885958311651 143764342983165490) (.w4 296330948612653070 139121732479295410 216670236035977246 62285003828168606))) (.seq (.seq (.w4 142921176689217610 150664070596598062 137857517502927038 159526194441821858) (.w4 64389799783502270 84655594324690722 63827786252356282 156860252400977682)) (.seq (.w4 111539877730652506 119560806417631022 147145959725926198 163330234107498642) (.w4 158967462147329998 32727587505672166 285488033090965470 145177297015215194)))) (.seq (.seq (.seq (.w4 62285003828172814 168678481991635110 8237582174457678 78604049910667790) (.w4 115758544884795830 64530112052270006 64811595626385326 163189672697860578)) (.seq (.w4 110694379102998510 146439351709536326 68231519192420774 142924981804011601) (.w4 183880059238158082 182892770772322726 137854364919861322 146578345513131682))) (.seq (.seq (.w4 64390070361459162 64953999596259106 149256596939147058 158967462162927566) (.w4 146967118434733998 135182719289590762 86911010633488470 146724413054849982)) (.seq (.w4 8237582174457678 64390070361459162 64953999596259106 149256596939147058) (.seq (.w4 158967462162927566 282923118483673006 25693248311725966 37651854424343522) (.w4 7670586232604394 282675521186338175 26107132788801806 33566898308055058)))))) (.seq (.seq (.seq (.seq (.w4 85361446498541618 7676100977038426 137856976324198766 149259268388626082) (.w4 110691183643398126 283942287309475910 8237582057932522 158967462151131834)) (.seq (.w4 11053189616345298 280707180478275890 70383776891694 30752878573454938) (.w4 143767826324325094 203302661614668918 144328379527008222 110695615959474054))) (.seq (.seq (.w4 150664070596858026 159108611945861310 64391015203541438 63685661353117474) (.w4 177543874316407034 141232038867307618 161076033315605830 143486849531842646)) (.seq (.w4 146441829974741538 145454189262606758 152955487206047978 260302868932530205) (.w4 497453888507902 282398435486011398 150664070514934510 159956575956308158)))) (.seq (.seq (.seq (.w4 143486424409641398 145456529997369770 280673681043685610 198650967097934850) (.w4 87334300940174090 144331721080510114 13589111304951750 65373712387215302)) (.seq (.w4 177548663205204330 141234658876920154 145460614627005114 159530824417607914) (.w4 163330835399121422 125330721405603906 64248628463208634 64953999540684786))) (.seq (.seq (.w4 64530112052266802 63685661350239422 143486424328114658 65416769421774798) (.w4 143200396584099625 183596333602768466 150099905154061386 8237582074581170)) (.seq (.w4 158967462140645446 183561008737488830 778542332972794 33430898034024318) (.seq (.w4 86345062728798206 135605047798206470 65377324537155518 146442272283100950) (.w4 150664036245246038 168678224286912702 8237582174457678 33429548370595910))))))) (.seq (.seq (.seq (.seq (.seq (.w4 86345062728799462 145460614627005114 271701268727562474 135604974735660154) (.w4 188800339385847750 60587624067825670 37655844610965506 272122150833557394)) (.seq (.w4 145457341873590442 158123531138302186 67485788439386510 64530112052266934) (.w4 64248628492049214 145599960569418210 295623404422631406 145171748041694015))) (.seq (.seq (.w4 37512169281363338 137856976336916666 230176413596196514 168675475506794478) (.w4 246045910822752322 33707412340408322 135605000423277470 52288381493381506)) (.seq (.w4 275920448206606418 145599956130271270 295028449446662126 33706630876169366) (.w4 144049155131507734 85641590026473502 8237582074579350 125335153883156314)))) (.seq (.seq (.seq (.w4 163049295909553958 287355111342545294 147989993988493309 42295951196097118) (.w4 60024540987851338 144327438966264834 135182577507573734 125334221792549414)) (.seq (.w4 161078382662059814 230183191139913794 65377006636175898 143486179518386362) (.w4 275920052998180814 65412220929249318 275918472373671885 24701290221764842))) (.seq (.seq (.w4 52713024885428166 150663885973029930 8237582074581182 229336206445449434) (.w4 70866331324452638 237078825448441638 143486179525333034 25545166508432191)) (.seq (.w4 144049155135439798 86204321042599966 118435662496996158 213854253600671710) (.seq (.w4 147286297942759682 164456761080484270 151370167510962242 65376718869305734) (.w4 168678224286912430 146578345513131682 142075274266969923 145175115399496630)))))) (.seq (.seq (.seq (.seq (.w4 275920052921371006 147289016443932710 136170518769373614 80721786599278995) (.w4 33565897548308970 145175896980129466 37508149191843210 147988099807516622)) (.seq (.w4 145597400765370458 136168349888616822 168678486286733498 8237582174457678) (.w4 169696221724741702 61014144593495713 150804816683271642 145452948139082794))) (.seq (.seq (.w4 61574477838123242 146727453961424978 56225307526893478 70392387929778) (.w4 2046949205147794 146442319682015274 150663817076874634 137438577790750910)) (.seq (.w4 144327439075182402 266099657498890938 85924564067225629 146724413091682390) (.w4 145460614627004334 146580535944347882 162626611151832898 143487047113576930)))) (.seq (.seq (.seq (.w4 62285002791292878 150664444254688362 8237582074581182 230178784417846379) (.w4 158970258170118366 143204756112085058 143489989088446710 146586514562551758)) (.seq (.w4 144331471952351042 149259444598119819 72698809168498718 80717319834108898) (.w4 145456538708281570 146723227570344006 8238320899658874 240494204963065862))) (.seq (.seq (.w4 174445188536668241 221875306975927482 125329402790612902 64247365721326202) (.w4 4438146576220162 260861425267314754 143486424339124090 146586514533846990)) (.seq (.w4 145456590136476714 169667162019795018 142079642147422442 59997316482407090) (.seq (.w4 146445918700111558 260861377961723922 144045547552575430 150663885808278922) (.w4 8237582074581182 42719588588557014 32863223586167834 240487818315894814))))))))
def a14 : List (Nat × Nat) := [(1299,42207735507153011700973888967000293449),(1375,172882552340426140277532933792082593816587),(1849,25512814434663225545023855257786819520189109811975257376497695),(963,94910048844195909029748812),(1684,9372004447516399394892),(1743,628935201593961115752617369676),(464,9371864811737084330060),(612,76774316605317384657010720),(1205,9371864800192212238412),(1890,9371864819433665724492),(1708,12756511424781059344647371932339502770322756525302247357415441)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 162629192437534785 137856714337095722 169661037352656546 145456530008513930) (.w4 189789374837784810 177548663205204330 111538597963698522 71567961425513798)) (.seq (.w4 32584716548114618 64389348750722862 63685691373322242 163190102061680418) (.w4 234684230910153186 159953011124932694 240454553815945082 143486179510256342))) (.seq (.seq (.w4 8237582074580942 169661037352652870 124595200867245450 110412384476007686) (.w4 123218499437531534 64251141107943206 146442272404080534 158967848694913550)) (.seq (.w4 168678224286912658 169659293603405474 80013632324836746 65379901367848926) (.w4 244920565090553926 7810950080954726 47503332609430246 230180631199026958)))) (.seq (.seq (.seq (.w4 34975415623029262 80717319834108974 150804816759163106 168678224286912706) (.w4 8237582174457678 169661037352652870 82967327663562122 281412547342700566)) (.seq (.w4 143764162553250966 26106819122888706 177682081954202526 142919166416724018) (.w4 80718531015151574 150804387113011458 65376757505003714 145171842453671766))) (.seq (.seq (.w4 156856786451106170 189786446579304806 161076016135212522 156574929142747222) (.w4 146441666803339614 85645786218828198 275923965780234238 145456538708284118)) (.seq (.w4 159147936693682410 260301842407956709 142081029424087790 71567961500488106) (.seq (.w4 63828438962997434 156715980132517670 64248607052599650 146442272393730410) (.w4 36807408165785686 85364311241723946 138141182906534274 65376757534629258)))))) (.seq (.seq (.seq (.seq (.w4 142360348322107462 8237582174458554 25545716168427331 85643192057136150) (.w4 15131910880037270 62425496501555182 146438797602918438 65380653047550478)) (.seq (.w4 61155799963636410 145171730737594390 62425496449388302 146438797602918438) (.w4 65380653047550478 85506606720586426 86206047513418126 8241563484753902))) (.seq (.seq (.w4 86238891248914474 70865047142338633 188238355792069562 85783693299224606) (.w4 214421051983990210 141234676058364498 140394065046212590 166423928963793826)) (.seq (.w4 71659557687394 86206116141539114 146438797735301290 168675784747454990) (.w4 65380652919623718 254527189253988562 147004668254293170 181763490688211430)))) (.seq (.seq (.seq (.w4 149960224276677514 140389851695485118 211370403500562 188803844056876730) (.w4 37515106959033522 150382586970574854 62422039056680254 230317151084548794)) (.seq (.w4 230180987748028334 64390976588291746 163051615282071330 143483864637444138) (.w4 288267410856284110 85924632711725734 148274179069118138 42293193827094638))) (.seq (.seq (.w4 37515106959032906 146438797675532294 265080964270854670 137852621235095362) (.w4 150382587047386786 168718085877338094 273101738303227041 29766469744169742)) (.seq (.w4 22737748029280070 211610912752794 275923008012615762 133916206400209894) (.seq (.w4 150241746439051150 137857517495980222 23859254293238134 164316023587540998) (.w4 16580860980695082 42578551278731925 158967853028678158 69882714033987794))))))) (.seq (.seq (.seq (.seq (.seq (.w4 95916934154356854 143207745331732518 129834290928750234 168678365993703086) (.w4 101262970205704042 64389520594374274 74384738465416994 158967436455514078)) (.seq (.w4 141234414057623618 34552120825283558 147986781375106926 16538259218698346) (.w4 158123367940296526 144047454428529318 161076016135212522 146442207934878234))) (.seq (.seq (.w4 16576183746890142 62984499438227537 141798145698105102 64391015254262230) (.w4 163051409123641122 141234538626093098 157279290887966702 269970192850686338)) (.seq (.w4 283661121643679446 111538937266115082 270290334365322566 64389348750722862) (.w4 63685691373326406 145597847540533026 143486179529396774 286300225522175950)))) (.seq (.seq (.seq (.w4 293091899158497906 171773074597682670 100564127366185954 129412593884271830) (.w4 137857135311263406 144889972388073334 164315984937681946 94507343091271646)) (.seq (.w4 63685661327296802 111536437414530374 140110210589329198 158120851047779462) (.w4 133071330493796518 163049295909553958 144327434755575026 158967436455512470))) (.seq (.seq (.w4 141234414057623618 86628912702623602 157982591796580350 141094479726449026) (.w4 30893143599650299 142923272374387086 238486264848909958 197951763707003878)) (.seq (.w4 139264346925240234 152349458708497062 64530112052267194 74805430467104654) (.seq (.w4 132227197629043086 133073327658307514 163049295909553958 144327434755575026) (.w4 158967436455512470 141234414057623618 139123828486902458 144047463036289494)))))) (.seq (.seq (.seq (.seq (.w4 56476959293116790 212482798323286 238486268995112918 147008069877040102) (.w4 197951755072774074 197670078167060558 115479170192182958 64390856340474042)) (.seq (.w4 74805533591275298 144893893715761554 37366930722852838 146437861440425842) (.w4 86345092792783398 150804816675410086 141656626522689454 157278964483166906))) (.seq (.seq (.w4 16576235299737998 298153672740771061 58618969933807630 36662538936295707) (.w4 112805278350381030 149959979565912482 142360348322107586 139404912505851766)) (.seq (.w4 1765176945772290 171777382487366158 254383454774168710 150101107766530014) (.w4 33429532343996598 139405131649847326 63125726498460078 234649425680076870)))) (.seq (.seq (.seq (.w4 13868065256177894 158825814122759186 111541647358365530 64672331317185746) (.w4 150942916973758246 168678224286912430 139264570270486350 146442216524415926)) (.seq (.w4 295623567557595662 36522106482104871 161078550186496006 143486342645488166) (.w4 145171739421642702 162626636856365594 140104897814632999 237497954150322142))) (.seq (.seq (.w4 207662800622651802 111256435701127402 236792780643436314 140394365690645990) (.w4 163048849321433638 141234645994115598 137857517494931438 157701181244379530)) (.seq (.w4 146409361098343350 237534525810479654 493695783863189 147284421002989574) (.seq (.w4 150385194072350282 142360348331151550 145171739421643450 145597894674682286) (.w4 235564132252457566 36521380406035349 158862677828108874 0))))))))
def a15 : List (Nat × Nat) := [(1198,139651667877964),(1960,2596433175123781686973707978096645),(1271,26919199664119654100306245080765014020),(1161,4787213229689146411656014188781613),(117,581893480580786072009740746817),(2118,7727907578760529319904031929614364),(1687,584376614841207061432330887213),(1673,4888642607960596460220761311289389),(1128,152667914912803028923378286015892643435069223901413381)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 150804713536557473 145171739421642946 145597894674682286 25689352742574686) (.w4 112770760708395082 137012315173620978 265783724113203986 171629996262097822)) (.seq (.w4 150804795197818054 1798833392390338 215967910158342117 142923289662660158) (.w4 166707736115089266 71363058926486 1764980521632946 64390856305215914))) (.seq (.seq (.w4 158829284472981282 159251655838466778 145597894690148418 16541085171653214) (.w4 141234676057444214 168678202811027438 157278964466258258 295623490336264590)) (.seq (.w4 152354728707129815 64530112052268986 265086079577790691 142360348326173002) (.w4 39307964954383034 138557356549799946 230039679090627830 32018764303634406)))) (.seq (.seq (.seq (.w4 141656592169898174 157701176931324602 147145959800770598 146543166506864622) (.w4 158971082804628710 42715586680790154 32863214996226070 87050352157196526)) (.seq (.w4 64248628463210182 142360348327612898 157701176931324602 162165027597127718) (.w4 89581986249509150 142075269936254966 87050356495159370 82263645368162386))) (.seq (.seq (.w4 63827906387052982 161076016134555430 164034518550780306 148271498930754114) (.w4 142360348322103534 157982037744620218 144049631989797238 129795405275402278)) (.seq (.w4 64394429758246066 157278964397709458 149256548676898522 80119792191475798) (.seq (.w4 116185602094077914 162489520013646554 168678202814044490 157701181226291538) (.w4 110412173845139494 64248628505676214 161075998954818594 87507877877977626)))))) (.seq (.seq (.seq (.seq (.w4 34133327225622493 145170974918509518 145456590271352750 143486845247881686) (.w4 141518297311449038 3027030693943443 255087400004554774 55384614746790442)) (.seq (.w4 221314186814489586 101265444100835394 139408275565648274 144045556016942954) (.w4 8376515653993942 157701361690546250 64248628498469238 142360348342424034))) (.seq (.seq (.w4 168674384587985470 138980939224518722 215403448365253619 142920012630920922) (.w4 156152566344254450 144049631989010826 64248628505677442 111536437414530374)) (.seq (.w4 163049295909816110 143484538914935314 8377104061632462 35576547715518502) (.w4 133777556273303145 105627808027052890 59181821154855771 102250271663792554)))) (.seq (.seq (.seq (.w4 8376515653993458 219062369675189338 162627182298732946 111537128995361334) (.w4 130678582730231110 64530103418947374 141234985214478130 163049527910535150)) (.seq (.w4 157701155475231062 87504038179049470 144049155311607813 51300732370721047) (.w4 146720186695091670 71144782608144466 137857517572791934 145597946230673406))) (.seq (.seq (.w4 147286306449723794 136170518769373614 274509512699710967 111256435760103474) (.w4 274651366806194310 151930325732626350 147286211970011178 136170518769373614)) (.seq (.w4 133352101037249371 140247323188332710 22308225625034610 23011917439374234) (.seq (.w4 34128843206755534 2469269276000382 52566764175560646 150382582636675758) (.w4 151930750930194362 159248962892533766 133775138276184130 109144096688280250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 288448756167151098 125753432080322634 164034016034885722 145601691423805506) (.w4 158261944993651062 16541093811916574 157982037756415998 16576651911958902)) (.seq (.w4 270849650674827613 3026253291389894 273527678882481474 223144147672435666) (.w4 255372895073668782 142923629007933306 140110674651979546 103797980234586002))) (.seq (.seq (.w4 141234650278993498 144331059731697594 125047880616446338 188942026006007334) (.w4 157278968779706762 111536420234137286 86065889779451694 142360348342419926)) (.seq (.w4 112772418621738870 267475777903332594 58617166077821838 137150084946008698) (.w4 150945558458732710 140390130862985914 285951481672437994 32299960154522529)))) (.seq (.seq (.seq (.w4 150945558354006938 116603425094016795 280142340983426002 142081372887126254) (.w4 137861095203214230 115195788224958494 64248628454952082 86065284343468514)) (.seq (.w4 146439970255734230 223284502837662222 63828267294461994 157700734568436986) (.w4 157278487743762970 213151412222890682 116603425094016959 154358030377225170))) (.seq (.seq (.w4 13722607398101009 154323026154951578 142081372887126254 285909257846461334) (.w4 146720186721568506 162629196716511298 150100815807713322 144330501385949102)) (.seq (.w4 70582472622934402 157983596731895266 78606687019667842 86065889779189542) (.seq (.w4 142360348342419926 80121321246494802 158967462235670794 213151399559106290) (.w4 137857130972385142 163044884998459874 146971628149346286 32307510781615822)))))) (.seq (.seq (.seq (.seq (.w4 70383806907554 150806474396729482 146723262000730306 145601021411008002) (.w4 163049296006812174 205023672063692782 77478184470908585 142641535653189354)) (.seq (.w4 14714435682897886 204988345837748630 141656592161642834 64391461942530390) (.w4 64811595633329954 163187739960738830 162486131361517666 157983596731894818))) (.seq (.seq (.w4 156012305615098242 270290823912951014 162626611185127494 163047006782165690) (.w4 213151365095428078 295619599028785158 8093434390548763 143202329421221698)) (.seq (.w4 183737273034019914 24844867787754570 146581639869304906 229336180570004846) (.seq (.w4 156012653500764686 109285286230429518 157983596731895070 158123544033693678) (.w4 145453308905721806 145173332860540842 280107488130042250 147004676747755606))))) (.seq (.seq (.seq (.w4 168678353192945890 226519028942475294 633565698655466 23152036302487558) (.w4 3034405296473018 36525967540421954 63544331077748182 41308297551054663)) (.seq (.w4 142919944022852502 269866133361985734 36525984721080130 145452952325918750) (.w4 33570394530422263 32722761005339894 22311081666478086 269870969488873930))) (.seq (.seq (.w4 289008909890028226 137857517502927038 63828267157620694 158123380825199866) (.w4 64248628446433654 213151364996862434 85924666979454982 164034561483805094)) (.seq (.w4 163049081313499538 86065284261548014 303788101937627606 33707652947709918) (.seq (.w4 116605353595441070 302943204350988986 65517773246268606 272825872514355274) (.w4 33707979365224422 302937458747835286 230325135425602238 251367846))))))))
def a16 : List (Nat × Nat) := [(12,43299773897199068113818752874352245054530151333893),(1592,64306576929587404964012102681439232146),(1158,112159246671948),(1572,4315541325971679226832098384353643253478867082),(726,209827344154906510528974302679691505566468759518686760175312060562),(1605,277698992730371664573239335730291438600197),(117,8670888543536949387340),(1990,30906883651468658694122147322026778638),(1096,563549973672325142265352006430824483405966),(1514,8670888555081821478988),(1094,8670902071928017543244),(2152,87400878765264022828103711879336427562),(1917,4005458501586127292615771047279272489120485263408689032350745264599449929271815043650561363009578)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154041650169715017 113229814245295118 63826411731748646 188944993841516574) (.w4 16539281334012298 157982630452072834 141234676057444174 163049527910535150)) (.seq (.w4 224407881643757391 272826096096316902 4999906896551499 23573535742559414) (.w4 146720435801490066 32300282359127626 145602176621151142 150945558466592838))) (.seq (.seq (.w4 168678224286912430 36525593867915086 212276562935087806 147004217268178646) (.w4 145601021411005114 162483391018765954 161075998954818594 143486845311455006)) (.seq (.w4 212342446678806478 59469609929218681 633342324442422 32863210731667470) (.w4 149957715871859606 138842138755403958 262871465701344270 289293958304436189)))) (.seq (.seq (.seq (.w4 128145561353132750 133075316228298642 270288311470590958 161078528690949350) (.w4 145597087086353774 146442319682014642 143486084922679714 156012481718587342)) (.seq (.w4 302976963955724150 137430176710991005 133630853156110938 237499427326201762) (.w4 145597087085960558 142360348342032758 144045599020094138 204845379358989471))) (.seq (.seq (.w4 2080793757812514 291932460833512473 1622954383704494 147288943423717438) (.w4 272824098721831962 146442216537264170 144045839410207902 168678224286912430)) (.seq (.w4 142078701560467994 32581704685691090 42300361951744122 150805980689929522) (.seq (.w4 158967852982145218 15131219200509174 30755527710449874 197674815421747278) (.w4 278589873361323170 289290419315351778 139264892377829358 63543781446848554)))))) (.seq (.seq (.seq (.seq (.w4 64391461828235338 47363977241790242 46796742023518214 296182183830683654) (.w4 149960361677753742 32581700575137642 42300361951744122 305476480392434994)) (.seq (.w4 155171131858158522 63543437813946222 2042654370236198 150804808095308178) (.w4 123501383168889026 26389642867052090 158967436495097930 137856856135110722))) (.seq (.seq (.w4 141234448416314042 63552297283461330 33566880987284678 111115603782435739) (.w4 130254519069777314 130855445209878150 146863956658034009 271842217889958438)) (.seq (.w4 44687865671389522 158967436495097930 142361117118107730 212306970229018606) (.seq (.w4 305509302373911002 104255535876473413 133493895193235533 254251595025551294) (.w4 64671584124735698 156010905412372262 272824098721829206 146442207934877318))))) (.seq (.seq (.seq (.w4 147004217268180882 142360176548974006 112770537282277358 137012315173620978) (.w4 32021964295577106 204847887539838338 266910620308933930 104220733868411958)) (.seq (.w4 32863786278789318 70375187350298 4433370474414094 147285507488030946) (.w4 146719637055016734 159249319375216202 137999586403881026 149960280055286766))) (.seq (.seq (.w4 150945558458601642 156011850334932910 142078731608330582 168683124845383094) (.w4 58900431051923666 62985835036606594 58938141978857654 121389899908584697)) (.seq (.w4 140107611138529130 74665423270382742 143208505507515634 36662117864250786) (.seq (.w4 278589993495105442 62985835037131974 109990876329345774 150804799495016010) (.w4 142360348322107586 137857135255556634 229895716030188982 147286297869357098))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136170518769373614 79732139134525650 146582481609491302 180497068090136086) (.w4 10345478915690298 497003011448194 36381759578898438 4433370474155890)) (.seq (.w4 62985835022327534 125333169525555950 111395687065390374 150804795165972714) (.w4 168678224284815554 33710947180416846 158263748950825350 146442216526385262))) (.seq (.seq (.w4 253084649231686006 147285241294160598 136170518769373614 33715873512624070) (.w4 229336205220350958 210934646579469338 265082789748084805 162627156534693794)) (.seq (.w4 64248628495848122 142360348342424034 15135504631828478 212025499549631730) (.w4 144893614527682554 139120117522433458 166704540670431198 352838010208850)))) (.seq (.seq (.seq (.w4 1619771793408002 158970163721076798 163471061850329518 150804614695556970) (.w4 138841739328295106 302941848288825286 107454101135758010 161076016135211542)) (.seq (.w4 142360348342422678 140811534683840722 263821250371847818 123501353085898930) (.w4 64248628494271422 263852083954650698 295338858440364021 278589873361323170))) (.seq (.seq (.w4 141656794030612706 158967436370711226 234406402418581707 351983362311470) (.w4 251286852070080518 146868582306485494 191476954365497058 143486471575900326)) (.seq (.w4 64248628492046278 207663174300406190 111539607171436614 152352675564160814) (.seq (.w4 118052590084886570 14284870104981457 238484035612514578 146581695582637222) (.w4 44684957917846858 230325105348382794 150523603699568682 142078701546705086)))))) (.seq (.seq (.seq (.seq (.w4 168683124845383094 113368962560361406 19918699095331354 7952644141981906) (.w4 70375216979870 150523320087806082 302976865182748862 215197242037345)) (.seq (.w4 283379127104248526 26390201346626450 265083532777427018 229336180567642550) (.w4 161074663296930318 149959073081527446 142360348331020470 142079255617802938))) (.seq (.seq (.w4 56232639106550767 70392391075306 270286481682665546 227788098128518990) (.w4 158267395444380130 142360348330627114 142079470371409850 184972850387028974)) (.seq (.w4 147571749886166030 251288059197851258 211121282287238 4433370474151938) (.seq (.w4 141516146738925746 302418699740971966 59040800394386041 286611905787134358) (.w4 234966998646195386 26390201346100622 33711230658744486 144018864045887918))))) (.seq (.seq (.seq (.w4 18226056779734490 142360348327746070 295624057261461934 146860507682996743) (.w4 141797106265293954 139264892402341518 128707789730125455 111256667629361386)) (.seq (.w4 203158384874030874 144331940310355874 142360348322107570 168677627281216026) (.w4 92297629607858274 140107565022778017 51443372421482270 121394422541914182))) (.seq (.seq (.w4 199499785774761730 51864579844014586 41730471348470350 4573983403999238) (.w4 122091083536597118 150804812380311722 141515889034334126 168677627294712766)) (.seq (.w4 146446584507597318 281971893819216398 6407907781610478 63122677114934018) (.seq (.w4 265644610153415806 109142139157676814 18655295677071362 144049223979044854) (.w4 24735367369397390 0 0 0))))))))
def a17 : List (Nat × Nat) := [(979,1058458074094657612),(1938,5172640919739958836310665868886162),(1508,71032029773235419830181964),(1867,220523745284959165475885552376294221889553),(1831,344403642520833514607290411006724822876177),(14,5172640919739368387356477745086598),(1798,2920951733013374941386926274519045),(2055,21924331076873290850191241066189456367730861154308),(230,1382802750974995296279396798035257622886752261),(929,692856442334831445110157260602559893225611),(740,762647536285007732151704715269),(418,2535585960821633697109937374765061),(1054,340322414742106862599777794129565532176518),(1498,4137968120635676445266571776311301),(1161,5111731783347573291574204541009985),(2152,5537414772230138025977850789969931),(763,581893478994109324261801287722),(2003,4766871396845775190817630421786683),(2148,20771520191042058423883464419290996753),(129,596748761568462711963076878340),(1443,371180496523767860394639051225844747401709421018349600),(655,1961818806182987320370734368998636564837920988715970551813),(1417,4766871379920112694880583524245552),(175,9470433882032800886308051272354622135662463538002954444763727118001892661937128743302742627332296280281863749637)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 138275361849541309 147567768541664806 146446584507597318 33715233579536250) (.w4 149960365974687670 142078873345396914 142892341368785902 130116083731209094)) (.seq (.w4 146581940267191942 141794954459942990 42999814675042842 27655541513981366) (.w4 211739923255202 150383652073308290 122089906439782930 147008632517886702))) (.seq (.seq (.w4 142361117118111566 162626636839587822 295623597663653830 149964222848991751) (.w4 116462692056080043 30615808045715158 160653515899868166 199499862998189430)) (.seq (.w4 143208823402600454 40607010995242002 123498166103514862 149960361674740874) (.w4 139264334040076458 44688406837267438 42999818988359778 46513875192971794)))) (.seq (.seq (.seq (.w4 56226166347988998 5136941994935574 122089919325078690 147008632517886702) (.w4 142361117118111566 162626636839587822 11857690941263814 265507402877573602)) (.seq (.w4 47645689285381950 140246846483272618 22167488054498282 2464510491428382) (.w4 18229720286429690 7389991612782886 51863480341038510 5841308034729298))) (.seq (.seq (.w4 492591986966874 4714708007583766 4433370474414218 149678822252807366) (.w4 150241849541595298 107457322361360562 146438720434147194 272824098704790030)) (.seq (.w4 168678086976933970 142078804628017102 63543437973292371 2040760291496006) (.seq (.w4 26389741640161814 146441834285434102 141235032529116746 163049527910535150) (.w4 147003585926991694 144011098745020238 233983025812150162 281969020491862418)))))) (.seq (.seq (.seq (.seq (.w4 163048724752698350 283801548783853778 33570879709315270 142925072128345106) (.w4 183735254362951654 182752106243099682 116187045181982486 64248607021796426)) (.seq (.w4 233980990192947270 149960237133667694 163049527910535150 295622373626286418) (.w4 144332172104466631 33706871365640410 115903525877780446 168678481987835578))) (.seq (.seq (.w4 141237098431451702 188800631266411422 118432759096873058 136168435633686310) (.w4 295940098132218394 136446109553465677 179939714437156698 164034561421022558)) (.seq (.w4 71071122788418 139404985664996530 161076016135210974 142360348342423326) (.w4 13862996043342034 36662362679739714 68049321185218534 144330539998579246)))) (.seq (.seq (.seq (.w4 33566133877277586 295900816406941662 150945558587707466 107457309472920250) (.w4 32581100220387394 147569018278576130 125329505788301178 136168435633686310)) (.seq (.w4 295940098132218394 143202471126835357 36381759713251350 166704540784985102) (.w4 295904965197234690 72333722060986 161081084176041762 150804722172761334))) (.seq (.seq (.w4 142360348322107586 107457309496382138 220439122385506170 64250221874579642) (.w4 137298656367810962 20592095146484154 23864245058207746 302660373231108602)) (.seq (.w4 168678224284815162 159248847011779098 137290440096813122 60447744619684050) (.seq (.w4 23855990011270582 150945558352560634 195590944634376042 125896647755366973) (.w4 25686612543605790 163048724752699226 144329569335971662 63548457649803962))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9222581181023518 220466587804180050 41307868072183426 149960361549824586) (.w4 195555760262418542 144048098699055070 159248847068797454 6970759990153282)) (.seq (.w4 116467741841268946 147004779914922210 168678207032067854 129802620811545582) (.w4 272401401005017782 96514643307335094 142638821013919309 92119238381734098))) (.seq (.seq (.w4 133493989646733302 20481580424956598 27656336200761558 211121265512530) (.w4 41729943181264306 244821195545314458 141234654581952678 147989719004155854)) (.seq (.w4 107316103735873654 195559144622068410 139404878274826206 295907731165088750) (.w4 162626636856365038 112772044959580358 224412322656226358 111819402792082494)))) (.seq (.seq (.seq (.w4 66226181750327522 149964119723022294 107316103846629294 25690721784268686) (.w4 32162697407172682 150806946839069598 163049527910535362 144327314492428110)) (.seq (.w4 107458310205019574 143490899765563390 139405445187047854 158653063163871430) (.w4 30615808047023538 286754138077988418 150241849541330450 49365029233561514))) (.seq (.seq (.w4 79449123513245069 30892817277194230 140810801423913038 200907250949883258) (.w4 27937664915408002 46937767042549166 774071265068306 21322371713925138)) (.seq (.w4 31743826419319386 163048724750602406 164034561477119822 107319806029923254) (.seq (.w4 142924887416311222 168678134059045646 295907731148965062 162626636856365038) (.w4 214660823978148038 142640255578218866 150241965394825206 10625695466590158)))))) (.seq (.seq (.seq (.seq (.w4 10344211875169410 139266472823428538 244813644856755398 195559144673709034) (.w4 144048098699055070 159248847068797454 6970759990153282 133033054962258618)) (.seq (.w4 126738006070200102 146863642992644990 40603390437426030 147001571480899130) (.w4 10486508398247946 31742275969810726 141653066089170118 33430168011607926))) (.seq (.seq (.w4 195559144658636214 144048098699055070 159248847068797454 6970759990153282) (.w4 220466385892610746 111822781955285202 214697059337702430 220469753098343410)) (.seq (.w4 144330063242135438 141235307410298294 137857345720750030 295907731254873070) (.seq (.w4 162626636856365038 171673573134368966 238620722947883933 58167050287783702) (.w4 59463025735703942 47116476424589478 134342649346464329 168678224284815430))))) (.seq (.seq (.seq (.w4 65098606854578103 301254994629068778 193168673210699558 200346959486848982) (.w4 139264316990756206 63120941779849002 146863316723762498 246364304325676766)) (.seq (.w4 144329122696204254 301812310563553786 47076713503457862 150804795307917866) (.w4 272824107492380866 141234414081085262 36665395058246582 234681602385842150))) (.seq (.seq (.w4 146442216522850522 42019161859363342 265783341655851030 150804614702895270) (.w4 272824107492380866 141234414081085262 143489031396069350 6971468644684206)) (.seq (.w4 179476078227169498 286190277436444578 63128281969266170 17807696852230070) (.seq (.w4 150945558458211714 147988748342858266 36666511646724214 147007588837297570) (.w4 142361117118111306 19532564355289006 0 0))))))))
def a18 : List (Nat × Nat) := [(763,71031918822523110871801915),(49,71031919074724690004549691),(2102,71031918691897280463069195),(2150,42374051206473069427843694361197027462),(1389,2332665293068976572086845509443589),(1276,104913019222071188406909294111742945187033129006566777170930065454),(1427,114852675792885824166002733),(350,18481994565986329847620103397004434528680804952878246502203424),(1219,581893480027325172214355468347),(1695,37783174906860528359153669),(334,89063387194329254128999926290759245852),(2029,40047821091646550776726445073774673996),(1750,11318181306691547175585443063406726),(138,384642479382126620542495955796748946492998499893854213)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 143490899565156877 6971468644684206 63129479107944658 33433930504409094) (.w4 20162486712599114 246362899760483834 60306741891637174 144048098691057282)) (.seq (.w4 238624773160109074 168678086968414290 171633737310080974 159248847068797454) (.w4 295619307042705474 193021488940746419 133916017421649210 144893086322597830))) (.seq (.seq (.w4 107173523688328222 144329122810370906 78479808070138 147007588837295794) (.w4 150804795174755914 168678224284815554 234683041168429594 146442216522850522)) (.seq (.w4 144045839392903694 60350219870998502 139261666773242861 179546634738929774) (.w4 136585794787672609 44404122878640683 216387073082724422 27656335995241030)))) (.seq (.seq (.seq (.w4 41448468073611282 141234645991628370 163049527910535150 147001618851106882) (.w4 125610374133419998 66361310087941418 146578156474272954 142920197309662990)) (.seq (.w4 17807473434890246 150945558348628882 168678224286912430 164033711073202714) (.w4 25685710494962234 130822793666072658 146864042424598586 31318418397793718))) (.seq (.seq (.w4 140812261721574294 279997858247941714 27515439814352878 633320864678194) (.w4 32863210731143182 179515152609903098 60310491287585990 33430391330374674)) (.seq (.w4 168678224284815358 107457322357821978 159248847068797454 295619307042705474) (.seq (.w4 161077412148577207 188977206065304826 121669596742491193 493853753182766) (.w4 26107742683595906 81983660877353038 150243790848071786 234684411264307538)))))) (.seq (.seq (.seq (.seq (.w4 162626636856369370 146720770909474642 211040590528716362 161076016135212394) (.w4 14567354608980146 146580793668866014 63826605145260090 128145196261774586)) (.seq (.w4 6970910193683438 142361117141569618 211080069871243246 280001603275530389) (.w4 104216958383489322 90851286579091310 268461674687694630 188942025967077334))) (.seq (.seq (.w4 141234474168551982 234683041191890894 146442216522850522 168677790368076302) (.w4 295620114482007426 9222581356500847 41588247827520922 223956043495703566)) (.seq (.w4 2043135523358598 54931106081477186 494163956670662 44403942482837510) (.seq (.w4 150382586949475738 266663114171941902 10204449305854877 271979566636663006) (.w4 150801243370754118 142360348322107586 146441593770807994 36525864450069006))))) (.seq (.seq (.seq (.w4 33605552871376070 117453888797216033 80716447947104706 143486179514449978) (.w4 162767881159643086 218604089164763702 188944040433356434 63828447539694730)) (.seq (.w4 245518904296802102 121671469382439078 197388808371669914 71425720760340438) (.w4 76354457651448494 88737333774059966 64107890959257130 224412236740763246))) (.seq (.seq (.w4 163053659765148850 164316027885785426 121671770036572266 104501169295394574) (.w4 211036888271619946 159253498461356982 146723794581523438 137852582581837386)) (.seq (.w4 141234448416314042 216385397236801746 194006642773788046 149960361584427094) (.seq (.w4 76884165583638422 230318860619548454 303784280522297826 117447373402869734) (.w4 33570252574231450 146725271937025222 142360279608008266 107457279431611066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 159248847068797454 33425366236729410 24848500201595090 302796708382449022) (.w4 143209630863131662 163049527910535086 146442216522848782 137149711178732046)) (.seq (.w4 493853690667218 117481376647028454 125897437998942693 93423327698161018) (.w4 271557388397645065 70725503697624526 64107869479832662 141232769034028822))) (.seq (.seq (.w4 137857345696239598 47359283732743102 104498008309567554 33429364896368386) (.w4 271591447367721178 13864087862316297 33149324272241127 140809293766787622)) (.seq (.w4 89161603447462970 63123952574733862 138842138755403954 138002137652596802) (.w4 137155122737123254 33427191533342794 168678086814400710 265930761248678098)))) (.seq (.seq (.seq (.w4 41447196817818922 144327052410167014 146581283303916562 93383801280071422) (.w4 141234671762215078 234683968910069710 146442216522850522 33710839683027470)) (.seq (.w4 33427191574108014 238447340705876974 302799427116932486 173181776570025398) (.w4 52145041217881402 351867360583042 27796515091185678 104084548862018330))) (.seq (.seq (.w4 150101107746343518 150945558458732722 159248847068797454 137993320084738114) (.w4 211036892565275574 67772158435107026 270858515617618142 273102361021580934)) (.seq (.w4 150097645898106054 164456099636252590 146442216519045686 116462713436049934) (.seq (.w4 36565584336195654 144329092579533177 168678353076814862 59427520209162026) (.w4 45951123030081558 150520665827906570 142926201573281982 188944006073582527)))))) (.seq (.seq (.seq (.seq (.w4 125047214820756570 289008179809684966 211038713531011146 159253498461356982) (.w4 107453285111631938 168678224286912430 10593776555332122 259314330866091574)) (.seq (.w4 289008652279549894 63828267314126778 142360279584150778 122796737932758606) (.w4 145597293275714234 159251630083873274 295623473223110722 234258689866112203))) (.seq (.seq (.w4 195698293090748010 41729234399862290 70375194820910 296182179539517454) (.w4 14285634840368442 107457653081575366 233980517667505130 148271460278145562)) (.seq (.w4 229336206336793102 295627007901765614 125189979568374167 140810745731156766) (.seq (.w4 276624376067592214 145597362119450194 59181387463072250 159251629958038086) (.w4 295623473223110722 37367420254192343 150382591195939138 118577671355138375))))) (.seq (.seq (.seq (.w4 125469427286608986 127406441512635878 100138607856783038 144892497787686418) (.w4 11471361708073366 53270511795508846 70388111836382 352472953324018)) (.seq (.w4 57777220961375698 234258174308976374 149956062304076962 145174969240588466) (.w4 146442216607781434 136590128481507702 140107998737010486 164316023570763726))) (.seq (.seq (.w4 134338908572684330 295623571950866502 493223489864407 146442216607777494) (.w4 140812253132167542 142360245228211678 168678353127411630 233980517687169598)) (.seq (.w4 138283604024562202 195699753314880978 164033887169085702 163051520778375742) (.seq (.w4 146582193806315630 146442216607781902 142919995447777654 9262511574815418) (.w4 124946931698699729 0 0 0))))))))
def a19 : List (Nat × Nat) := [(1275,3488883970992461418086673695375365),(297,83930827075834138266080148947132430255932935661451314168917622789),(1342,732329196897660306871908715066294273196166),(1219,129364397809708750037295249),(1749,47865918249511387123606708733865319209048467472396),(1932,347130056003624188553411084952804500054150),(1894,21923907362714518768351551887542271538665684729885),(238,21924799509589564397715518982969282197266372993029),(1744,1563334790227558585251172225863913503726080447578257719411),(1469,1427416491869897258413788825422862061576355850),(834,93546610592320251525137398917152425490770669118537738),(239,2274949626020847818748637797008793844364828677),(763,8670888512194492244027),(1842,40047760244409276639857464343467139082),(101,40047760244404138262402244400445399050),(891,1230589779711052801928429379730),(65,14263107816450784166859251935417289409047137649132252107636746),(887,23386724915535219847394527107708419804532514226225)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 9222499639173577 141235582291611370 35259218493509582 145597946230673374) (.w4 159251630083873274 295623473223110722 198936488031589391 144330110503683862)) (.seq (.w4 141234289392160210 164316023590817742 23894666308816618 198937166514163041) (.w4 285771290595755806 134334660650536866 141515889032237234 145597898966369258))) (.seq (.seq (.w4 148271460292303354 229336206336793102 493223441010670 259309258402103598) (.w4 145174651417726370 295623301310911162 63122166056256167 775870831857734)) (.seq (.w4 259309258402103606 128849377650217142 146722579069472798 259348368238908090) (.w4 150520670131657337 144291546982060222 285775160375579806 59040014181011526)))) (.seq (.seq (.seq (.w4 230322661431771146 163471061850329510 145175480341303294 141516692173949934) (.w4 133071120045769706 136168435633686310 20939045885907482 122801707340863817)) (.seq (.w4 161076016135212522 59181821142670851 146586183706285302 136164157899480578) (.w4 142360348432076898 142923397080093370 265087307938438347 272823317131760018))) (.seq (.seq (.w4 168678224286912430 125435983518175770 145601652855212158 143486179629666706) (.w4 134337680145977294 125441008658616390 58166994639587454 775488612932998)) (.seq (.w4 149956440255037458 184542683507658934 147989993915225510 264204744911294562) (.seq (.w4 173464716243964454 70383793931454 265925397698512178 150382582649524638) (.w4 142360348331020470 147004702518870622 139405471032575735 42719121438871954)))))) (.seq (.seq (.seq (.seq (.w4 59180116001358354 35114654090593922 285771767333326846 143486458687327978) (.w4 156012481718587342 147008220192115694 188768257013255538 18648359344476994)) (.seq (.w4 58618969933807630 121390479638204830 265082338664845218 121109094948210434) (.w4 15133614748569674 353112970040974 286193902551762106 161076016135212522))) (.seq (.seq (.w4 162626636856365146 145597276196639258 234506669438868846 143486205189226926) (.w4 162626636856365006 203198770638688298 30752380349384261 2891318383808502)) (.seq (.w4 238481243914964998 150523333108371870 63125013537951930 4715975077730830) (.seq (.w4 57492563221087686 138280344047517710 167974279150247878 161076016135212522) (.w4 162626636856365146 145597276196639258 295624241945320814 143206572846910027))))) (.seq (.seq (.seq (.w4 107034113464274934 218363032985210738 286192510935966086 41589892850847210) (.w4 230316910490748994 188803835351601634 163048724752699310 122796737932758862)) (.seq (.w4 147002233121477306 146442216525860210 134342022341661198 109993194487645826) (.w4 64536283920142818 101404450649212710 294607963571294546 34836950171454422))) (.seq (.seq (.w4 144330681765271042 137995909885134262 145175866896879786 73819876113354826) (.w4 20481550264240994 252132282222190814 17528953473929214 18648419453568450)) (.seq (.w4 27937664951452114 70375186956538 4433370474020878 149960013761683682) (.seq (.w4 159246394494619678 265083502612385858 15133804884070498 224409281811745331) (.w4 63968583741542882 43667489901973682 21745666425816414 57638914466185830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 43278115570917846 70375187087382 41307717739021482 30751796410254466) (.w4 144049206775186406 142083314297280606 138277384912045254 125191122202070750)) (.seq (.w4 148276158947067678 58619992273391726 63125206822490178 147008220189498734) (.w4 149960271460371826 150664074891956398 142360348322107582 128849420587831834))) (.seq (.seq (.w4 259349154285162526 74135733360728465 106894492597424133 40569852139473890) (.w4 142923332517299038 218076979582406734 74386331841795570 120545917381447994)) (.seq (.w4 43840996845489514 230316901841307426 147283072241177058 139264067752236278) (.w4 141239284546736042 132931520722702766 145174651393476382 163048587337206766)))) (.seq (.seq (.seq (.w4 63547260355940302 66927823742278858 195132847751632314 27937239695032330) (.w4 8519121458761894 230283986560680466 142888376980279626 102671143837829186)) (.seq (.w4 74419433196425070 224407911674745313 64672567527541790 150382647268412770) (.w4 266948596449480622 43278115762538561 102668622698577922 145175308550737774))) (.seq (.seq (.w4 41695752026132578 206819659942002702 143204798934614102 100420443616381918) (.w4 147567433436301378 301956531195678590 266913609636974510 107457502775152206)) (.seq (.w4 143486213889527630 155769128848655066 41451672369176245 270852197590438558) (.seq (.w4 64954712504075234 129833741194824890 2044771861597830 150945536980620986) (.w4 64109536014176122 144893996779638118 52570912991677398 144330540035018818)))))) (.seq (.seq (.seq (.seq (.w4 259313218217642974 137861584944958242 141234448416313882 168677159136595534) (.w4 35119480595128530 265501282558451383 144608394229908246 147003366880775014)) (.seq (.w4 52570912991682230 106893375978016790 139264892379533170 162626636808130590) (.w4 100318558436655834 184582805937000525 18653672217972242 70383776893582))) (.seq (.seq (.w4 27515031550364310 142922327500457782 136168014790463462 133638695637555434) (.w4 150382492591652922 142360348322107586 139264720604303290 146583057093169582)) (.seq (.w4 295623524637806446 42719121438842559 70383793930838 51304945800513170) (.seq (.w4 138986720230835966 155729091122891550 150804808079442650 141239284546739402) (.w4 120684352746097954 145175866876829090 142360945319414766 54396767044997102))))) (.seq (.seq (.seq (.w4 137434639205598338 140110507060303346 158688796046594118 57070853327094166) (.w4 211117030048922 147289450267611618 150804816675411190 168678224286912430)) (.seq (.w4 139405131647750682 62984989010104750 30188532949354071 231728644839119426) (.w4 191477547017505026 238484009924104078 45669544929329558 4857245125771562))) (.seq (.seq (.w4 28077143959601170 148126831437742870 147002228638158954 138981394435477518) (.w4 149823927812558814 128849420599890102 259313969913073694 57109198871269242)) (.seq (.w4 23018248169919093 41447192468324882 142920841690416278 138981411615215698) (.seq (.w4 137997537731612850 171493703017267906 41306454997140110 238445884576702034) (.w4 59040800317316486 7564646441878682 0 0))))))))
def a20 : List (Nat × Nat) := [(101,14020088509201109229597),(1920,42374031010737404737936527113919217798),(860,9335137998013536821324),(1682,10080991475392944553387245165494368),(151,6105629250262127729802328117051420),(1232,6085460745346710431391540782145541),(1443,45197889824807776130010024657197309966),(2145,603021897467703690755826364240573085401222),(857,737773714687260731809072912450007583473779),(1842,8670888512196908253249),(526,73147428520064897606967442),(991,323988030301480469382319897026103387488260),(1080,8929138472911570690194),(1896,2787917137846629365729477657331763960104403059),(528,2274933284324882481489405791670580649956474885),(1965,425889156615290700449026670597),(1967,209825936661791307474686512579264999088341085575124904186617479213),(1106,4827797864399559339648826523353153),(405,46590717470428951883261624415386113427998025285697),(199,152668188933200127630518981577656995833453093639675918),(324,1427404240872946964941010631493702098958270469),(53,3206369050937971223681307928331220311911273993497928392735)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 251291043925525689 150523320126215414 137997361627205822 3026614110326642) (.w4 162626636807606278 155727772574093286 64109535989669282 137856302167821670)) (.seq (.w4 141234448416313882 62985173657391134 182334415428623562 23010723359821634) (.w4 70379734636658 42580119157805126 234684256645743794 69318072900326646))) (.seq (.seq (.w4 107035230153017306 24845129665807830 155727772573962246 64109535989669282) (.w4 137856302167821670 141234448416313882 259312101637427898 171493703120953554)) (.seq (.w4 275599898484343322 142641831823739654 7248515642103298 148127518628184074) (.w4 144612130954219626 150385675004216298 144893489965500454 72273667499431722)))) (.seq (.seq (.seq (.w4 3033769500018134 162626636807606278 155727772574093286 64109535989669282) (.w4 137856302167821670 141234448416313882 72309032260931614 4579201789395477)) (.seq (.w4 147846335962226726 27096378788253806 92822302943154022 198233139932237766) (.w4 23292065076544278 150382526898832582 137997537731743926 92851650307360214))) (.seq (.seq (.w4 147286040025829445 24842372297329230 143204799106715670 139122273661422550) (.w4 188942025967076950 118293915807846730 64110785779272042 164320232619577410)) (.seq (.w4 143486179531100686 128849377661620174 259313969913073694 144334981012818251) (.seq (.w4 282394106397133046 168678202818105506 26396926172565574 183735211394273246) (.w4 492729648615398 183593790927339522 164598069809450722 120826468907422218)))))) (.seq (.seq (.seq (.seq (.w4 63826373051616550 63687259174012710 227788098245691170 265086199921578466) (.w4 158264156970095030 143486458628739114 137857130967142350 168677159136595534)) (.seq (.w4 40570135725546698 142637871825493562 102390935945943106 78604797290154782) (.w4 64952272906685246 74806461287302950 2047602095884082 150945549878630802))) (.seq (.seq (.w4 163048724752699310 24844098866974542 145600845295849478 107034624569446822) (.w4 168677433979375646 234263035317952722 70379489526058 20481790674666262)) (.seq (.w4 149960035218164590 142923440015740958 59322386802578423 62981102150423666) (.w4 204709993426521998 64953750448314602 100419288265066278 150804812373365750)))) (.seq (.seq (.seq (.w4 116463538069245870 74524655622099014 185392704774934502 102811155519706070) (.w4 218499445394970298 128849420587831366 157559924018581534 123501550543901102)) (.seq (.w4 146442207934880970 143205541997776306 218533740734517074 66644859487852793) (.w4 65621992621542250 204742016627705734 204708335573079185 66078645330843462))) (.seq (.seq (.w4 101262596468836134 179795205927537466 147284055789079402 142360348322107166) (.w4 145175089467429098 81735789719392954 290699954525510717 64390491256985662)) (.seq (.w4 230318860415732978 218499234977616354 143486179517598922 139263951799914446) (.seq (.w4 159249276421344846 259312591262909122 146442207934877930 143203660802100658) (.w4 115233966209306654 294775981640194109 224410080700598342 63686795223306722))))))) (.seq (.seq (.seq (.seq (.seq (.w4 143486179485222678 24845026602061774 145600845295849478 83672201502462374) (.w4 107457502751427554 234263520553046714 70379489526058 21011043388424982)) (.seq (.w4 200909707496982070 177089888644040446 6691681506231142 146582447112786738) (.w4 204845791692916738 111400570553833234 64107891003426998 100982233923258134))) (.seq (.seq (.w4 227506636115348262 142076562703712838 7108795844334882 34980397649690754) (.w4 150241849541595102 145597581138268078 136168667601768870 145175089437153670)) (.seq (.w4 147283093814317166 209634722194231726 64953750448314602 100419288265066278) (.w4 103128661056883570 35115568880099313 103094696441094131 147284055966682938)))) (.seq (.seq (.seq (.w4 145175866889408430 143205245702705582 55811666635624446 226378056189804558) (.w4 147003499953985102 158967436372414326 64248628479594494 142360348342424034)) (.seq (.w4 69038615452553070 132366582135326890 95211812220636766 95352712913164358) (.w4 101264078246055622 74805533501228854 161081084196489010 143203660831459398))) (.seq (.seq (.w4 143486179518517414 137857345695584206 140951873930595918 123501550543901054) (.w4 146442207934880970 115233966187154866 205553022407476385 146582455720543554)) (.seq (.w4 161081084138561182 156012481694076846 145174651410779982 158967436382899182) (.seq (.w4 178952219848802390 123360877588189182 144327052477400102 259313969890921910) (.w4 493853850177518 47364476466697938 37366561349764878 64109376069795926)))))) (.seq (.seq (.seq (.seq (.w4 204846886892411470 41596029381871698 27799538748428134 102674236214284210) (.w4 129834303827808110 152352581146320886 133634563936031290 146833171313135686)) (.seq (.w4 183170466071253662 211117008552726 34978886073254186 287882808177528798) (.w4 130678372270804518 111397112969889558 146582172384303338 147564568909911762))) (.seq (.seq (.w4 150101107752768478 156011850334932910 107457502738059126 24845026596949926) (.w4 146442207934880970 144329809773923762 141516692137512374 106613068281127122)) (.seq (.w4 143766267264830254 87758119901400686 17524525371428482 142074505292089186) (.seq (.w4 43004302818217054 2046945043224810 141234658876788438 156012481694076910) (.w4 157560048592555854 141515987708088750 140957010602430290 144329809741939750))))) (.seq (.seq (.seq (.w4 123360877604965814 107460985993627978 11611119860746687 194006642741806478) (.w4 24844670010463990 44402769952706366 9113175469393678 23016482917389165)) (.seq (.w4 188806502526025730 146579539391480066 141519960658217406 140951873929023662) (.w4 123360877604966830 115194774774153922 168676433266937862 148975971399082194))) (.seq (.seq (.w4 42291617419695482 37370388211767822 233554215325507794 494842517717346) (.w4 147571702774435806 149957239112011914 145175063731572654 158967436264149422)) (.seq (.w4 149005908172803902 23441573031510649 211121532633622 70744565417110) (.seq (.w4 150382591365415242 24841478842027838 23438025249555607 233835605338292766) (.w4 24844756006936562 35256133484384354 45706421364398402 583143459657))))))))
def a21 : List (Nat × Nat) := [(165,87066665051430420177689152850724241413),(2095,153825243721679644045508937461307285839877),(659,96806655754037040098634009809373714132240264945570468701784178933905332887557),(2006,1732353478764583071634147922167608237734389240086542350800225642307592),(594,71939794188731297139621953),(1277,277701817928129338307028534340930194456581),(1454,975557808094109344255500755083),(1390,51344595615937888350124796626996379653),(1616,309519770607915910338990809093),(732,23295503729551459548054036815292022874330746732602),(2044,41873217453185671187431663767287726085),(529,1532648210242281063311177716957240004344095699865482690590),(818,71335294245775315799908382),(1460,1382802750974995296279396797972199530851196938),(1455,42374274397173745943491902717658488922),(64,167628027702342583204771910867453524610737423507513349),(1959,76473266012286156544770113),(1058,2274846170543528653737881271701169479744872479),(293,103675525603185472887818775982457445742232717942124316764705767429),(62,12655703808982601670876315427180964309136975127918727556874245),(324,170160293405093291565974063746375768719365),(135,4596155)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 131381857748978469 118296063209838826 66782401646364446 41307309810585490) (.w4 8798354456649918 42996696542552050 142360348322107570 162763663479870138)) (.seq (.w4 158967436393910838 148975104635372582 28116614843142226 113227671027258033) (.w4 115898590883422186 161081084136982306 28082890762683578 275779594664349766))) (.seq (.seq (.w4 24844609945666598 146441761270993318 140952359241716094 143486179517598026) (.w4 128849377661620174 259313969913073694 58485199129971019 59040645571348222)) (.seq (.w4 42573152504844370 150523320259514458 142360348322107582 159248941434344122) (.w4 22272977916858410 70937848779530 41311338408773158 62981420023873786)))) (.seq (.seq (.seq (.w4 158967298942111826 41588020199755606 44689397789852710 191477632917508038) (.w4 145597198860358630 139863026695868838 46092173875807541 34979066228051854)) (.seq (.w4 64391015267766238 144051070865575006 8800411725135930 147849247813469382) (.w4 52566592253268066 143486179517599902 145175695115227086 157137703105006574))) (.seq (.seq (.w4 158967436377524554 100424648463647783 142892186606440478 276905189558785814) (.w4 64390491261832902 144051070865575006 141234645965537338 137857345696239598)) (.seq (.w4 168677159136595534 157138196915887306 204879910922291530 35254764510709369) (.seq (.w4 74105359415836982 141234671762214710 10946825945550830 113928794300288989) (.w4 224414118053351366 64531537983246818 64670840907302870 101404450683553558)))))) (.seq (.seq (.seq (.seq (.w4 143486179517598518 259313798171398094 145595485207990178 57351373907792294) (.w4 102388303061517966 150525974466989934 140811789270454462 145175866856376650)) (.seq (.w4 259313308446690286 144051762414262863 147002228595169870 140815770616796862) (.w4 158967436377524554 107457502775151582 158682594257570655 59040800205375102))) (.seq (.seq (.w4 42573152504844370 144329419072933978 159249319375209510 141234671762215078) (.w4 163049527910535150 146580647611276490 158682594257568807 212899424700030)) (.seq (.w4 147002228635928106 141093934273859750 142044188280558006 110694275888389278) (.w4 201613876054396926 159815988748029654 133070630433394982 64389348811935014)))) (.seq (.seq (.seq (.w4 136168435633686290 143486832426553386 128849931712401358 259313969913073694) (.w4 229371394933460898 141230132032376921 146583069974269934 107035711195386286)) (.seq (.w4 229336206223282150 204883746291650590 67767542393936305 54958012877408135) (.w4 142083241237217426 144327898548078470 147286297762007902 128849377642352622))) (.seq (.seq (.w4 83673232289370026 107457502717743534 146438497080904942 62984499404544374) (.w4 295627007958388818 133069036963006207 64390491261832602 161081084196489294)) (.seq (.w4 143203660914951934 146442207834083370 142360348322109814 145175480361620154) (.seq (.w4 140815770708151278 301501884230078830 236931894634160574 59180128925586678) (.w4 146441718205843066 147004749882266650 144330007580183518 24840976430206918))))))) (.seq (.seq (.seq (.seq (.seq (.w4 229335957104296686 141234671762214982 137857517494931438 140815770676826142) (.w4 112772912345583982 224412322773272654 109145334676917462 141234645913903514)) (.seq (.w4 49718780962476266 45959051577982982 63547556708156394 265083502612385858) (.w4 64536331211015147 101403308187912150 74105783662906166 47358587918687758))) (.seq (.seq (.w4 121672044876074982 24844562726064134 141234289393861358 137857345696239598) (.w4 168677159136595534 157138196915887306 162626636838799690 25726774893023274)) (.seq (.w4 270955656088329029 224968881708928962 148972308742211114 150801024213517782) (.w4 141093539148534458 146438711755083682 74099071692116494 145177718134607914)))) (.seq (.seq (.seq (.w4 141234448416312302 26426016910086226 42432505387750645 55522650700840978) (.w4 266491783743180939 42433913976066930 39483980103878030 211129855181854)) (.seq (.w4 4715060205649934 296186414377271442 173887152117450378 161078211017642074) (.w4 101403333957584726 12173970991808978 288868099338345286 54962892057806294))) (.seq (.seq (.w4 142074956342429202 149818769490379502 168678464811241638 140812162932609562) (.w4 63547260300235122 162626636749410734 74102473088638154 145177718134607914)) (.seq (.w4 141234448416312302 20767542364053714 4579794512052230 160942133543895042) (.seq (.w4 148975714569097686 150382587022606766 44404616884588458 265083502612385858) (.w4 103094579289891026 136875971443234514 42438114575189190 168678468983915086)))))) (.seq (.seq (.seq (.seq (.w4 145595193155326018 143486213872885102 203198770525966254 21041558299153653) (.w4 46795217026089490 40603837186376998 143200817501898106 54962393841344922)) (.seq (.w4 49752254815998590 203154570921968906 137149487842787758 141234658876788894) (.w4 137857345696239598 107457502738059126 157137702994907834 44404616884586826))) (.seq (.seq (.w4 265083502612385858 295619878363404662 40603832824005359 49473713296182658) (.w4 55522616490525674 41448575493932454 83672734073425782 146438711755083670)) (.seq (.w4 259316912001192462 26392640619479770 34978558343354742 188803826835329022) (.seq (.w4 18789088242631062 142919363954148998 140814855995589358 107492846004013386) (.w4 119279078172989417 101121850390547550 156152566442433130 152353337080615490))))) (.seq (.seq (.seq (.w4 230288977111747514 142081755286936106 4998223207272422 56083891257672926) (.w4 287038580860978726 147570169441882178 300830970572509350 146720126718903058)) (.seq (.w4 142360176527482442 145173942743011310 673650688069670 133073868871895845) (.w4 64391036706557018 141656175536441118 119172691779719698 64394859242396949))) (.seq (.seq (.w4 198092758755252626 244430795877716498 64108213119555817 132229680104280546) (.w4 156152566308346658 105627567496434194 287174864471497507 274370725094035290)) (.seq (.w4 108301369326247694 100982233888392990 273527790667111202 156153219189902650) (.seq (.w4 128142116672705042 188800184869916378 272824098721563830 141234448416313166) (.w4 162626636975378502 145456624572370986 126919051860315118 279752387775630465))))))))
def a22 : List (Nat × Nat) := [(1923,1096875629786422196280772141190),(1058,913634509779244550279521640465),(763,1058458070336241729),(846,3095831829315647979446460767718795323981248675405731348538),(1736,181841060422604541582929946281778745792454199417430387390017486906),(901,5776237411724055129375125494166815855096578093),(1987,155351137221533106839085087)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55387350640959245 146863844905784474 127441770952724074 133775344358461606) (.w4 146438711852994642 224379278171771406 111117162740123730 279717705933196086)) (.seq (.w4 123501937202234030 144610992776220582 163045421822185502 10344469801930822) (.w4 43422091582708006 300830292060344498 188800184689823782 147008632517887158))) (.seq (.seq (.w4 142361117118107690 272366097457942510 123501516235415922 144326532811393998) (.w4 203019120628531934 146722703706494374 150382492525600330 168678224286912430)) (.seq (.w4 146582537401208654 18788770475614174 148271464573239886 142923315363386614) (.w4 45951883071357463 150523105352814518 107461832081608894 58160341648868998)))) (.seq (.seq (.seq (.w4 150804812294587682 76271157350326 44552230644941426 142083297032995206) (.w4 141094642999562246 150241849683152274 168678224286912430 145456401280995866)) (.seq (.w4 287038580862161462 145597894674680814 122375762420764770 122409512195526114) (.w4 112662049554367709 122797863215636906 209632859148455350 140105937193602962))) (.seq (.seq (.w4 226521950478995690 233839655632045266 149956058120523578 109989446029085850) (.w4 101262587922946282 101403333957587426 141234512777251622 145452767869733818)) (.seq (.w4 128846014589900022 58759681684213790 144048098806534214 143486845226259130) (.seq (.w4 60452653702025166 13725631034622078 143204614337531926 197674265762533318) (.w4 122799890510846030 62562291214127954 101543882539337466 125049147620396126)))))) (.seq (.seq (.seq (.seq (.w4 101262570699032358 74101352172292922 145177855446682554 149960112486548430) (.w4 141234671762215086 168678202811027438 164315667109711694 162626636975378502)) (.seq (.w4 147563520735776810 18797510761713662 42438114537836582 80440645455938322) (.w4 29347071367647190 277326302578149142 74101923468090030 150523174088281018))) (.seq (.seq (.w4 142360348322107586 296749179771228502 147004217254940710 108966897070314170) (.w4 106331078908382238 144334641669671154 25826065834774470 144052500912213850)) (.seq (.w4 142040344293084890 108302743692445938 143202342209258818 144329440465978030) (.w4 123501954471497574 105625746470145958 33851796241711938 20763386025021518)))) (.seq (.seq (.seq (.w4 147989981006201862 18797510761713662 128142327148123382 146720186808078042) (.w4 137853415805492810 141234448416314042 146440636108574790 143166244178432526)) (.seq (.w4 145177030761974642 144327031097328838 147567558065328510 128145668731244654) (.w4 147008632517887214 143486213894770510 107461832081608622 216986465966952514))) (.seq (.seq (.w4 142640749500369913 100983380613596950 35961651875353338 141234676057182238) (.w4 137857345696239598 137149788623671338 27656211570303218 107457511344901850)) (.seq (.w4 64494052608381626 160514423481501486 142078899058710446 143486179401990830) (.seq (.w4 213327823851294670 33855563096589309 146725340867794386 34274064632454730) (.w4 141234465481105650 137857517494931438 27659359705567270 42438114575188558))))))) (.seq (.seq (.seq (.seq (.seq (.w4 105625746514280983 50313803613966186 146865043148310074 144334641706108374) (.w4 66645057179423370 167130103405943018 70583739624395670 162626636853348818)) (.seq (.w4 133774150339465042 146722544709734438 142361117118111306 68857971309219822) (.w4 216245154655440678 152353298419748794 112805123657634318 66642690649950270))) (.seq (.seq (.w4 161080903863046526 112945465923540218 63685721442421846 141234645917959958) (.w4 137857345696239598 128145986520813606 234224520108511930 54959468991813066)) (.seq (.w4 43841443524445402 4433387649564694 14426354915417490 44407193871913058) (.w4 299707174333547990 143204674435614942 143486179440264410 52566807119990734)))) (.seq (.seq (.seq (.w4 299707174126194754 143203643618694982 103798242155106222 161048018414276314) (.w4 64670828028040138 107737856709560094 127723172761340919 144892253144681470)) (.seq (.w4 107737019222530514 163049527910535150 145138544701542438 139122230623011038) (.w4 55104200791886578 168678464811238598 146720435822071846 287038580753239870))) (.seq (.seq (.w4 98626238260121666 105623839352754205 139158381509021554 137289658296762697) (.w4 108019353161335867 144897587327471246 138001738314485646 145456276678315958)) (.seq (.w4 282851528918502382 66500436845466081 137015746966391618 142638606371987302) (.seq (.w4 143767590030477566 60871972618961594 50737554674745698 70383790916074) (.w4 163045713887823078 58758899994005738 103798109015311366 142077335728885466)))))) (.seq (.seq (.seq (.seq (.w4 44404831635316114 168678086968414282 226521297641213902 188803929841668194) (.w4 149956057992725686 146579539514032662 162626636808134622 142083640630382634)) (.seq (.w4 8660004971421074 149960297326772518 70584212089537746 137860695774790894) (.w4 141234448416314042 146440636108574790 42438114455261710 151231133949071402))) (.seq (.seq (.w4 88455566657000074 63826566325013514 91553419285563166 141234474152562102) (.w4 137857345696239598 103797808358298126 168677159136857818 66503377860922754)) (.seq (.w4 64671583936254602 111397125881530150 103802025921417158 146720186738347998) (.seq (.w4 142360348322111050 145456401287549626 146440636108574790 10344469670203918) (.w4 42438114575194406 137997696545394854 42152592568582678 24984630118383762))))) (.seq (.seq (.seq (.w4 45110845781804502 96054136971795618 247065062431328926 175996599388278774) (.w4 66221616174796758 254667240482742050 144329539271199274 142078925033505966)) (.seq (.w4 142924303295645542 62841073240048922 223284941002441966 64530696155105294) (.w4 76915809881886186 109144630297561054 111817899506075446 150522143366515814))) (.seq (.seq (.w4 142360348322107582 137857135262110394 162626636859641894 147989980894531626) (.w4 18792665950393590 43422001305292654 107461832081606278 6268021745290343)) (.seq (.w4 5700736941399446 6269933013110626 150664066301497502 5423694533071042) (.seq (.w4 180360921908581722 149960361673695394 147563520829362350 45529460110327978) (.w4 16404956152530318 275873794 0 0))))))))
def a23 : List (Nat × Nat) := [(414,14020088509201847689276),(133,1282576912618602588698078445640),(986,4928811817103440807972923078581975804795920530),(501,344404805534475170261269635354286625488901),(1892,1741125973800875877255991065758976713722876777837789061125),(2129,77432662729049312464288017470777294878),(765,2854769004506403718295639228100023863527653440),(988,389316926986424098916724649166423061667854),(270,708130114404925948502384812046),(737,626468691797481679277043318830),(308,1282582353928633102287432679496),(299,39879436306737108775827104882875310085),(793,1282647031459982484948279459912),(44,148113088292037741465156829524813825892209346104144325136514998277),(2104,2376354078330027935506103602199056310450934098341941729461447849942057409312667689160917389424728382516609029)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17523378796691581 160934986533502986 5136941999654426 44548588483972494) (.w4 42999745987678274 188803852629643334 197635792660137142 67627694038650574)) (.seq (.w4 160938491284100934 775772076580822 143483181604470930 147990118436114970) (.w4 224409852969686262 106331516943404134 144329088341708214 142075853869355046))) (.seq (.seq (.w4 141093775371341890 58759819145708826 287038580849316030 286789142030388206) (.w4 113650437539433605 303788266070417578 152352654168885082 123501456240479818)) (.seq (.w4 109988612849963487 128708756259541474 29488915878612406 56651192229500390) (.w4 150523315920377190 287038580844597434 145597894674682286 5422814113927134)))) (.seq (.seq (.seq (.w4 149678800826080970 73505456640037562 80433697470352946 233136002539128678) (.w4 173744743848805962 113649428182668798 164456353045876902 141236918042824938)) (.seq (.w4 146582429933047222 143205357372645342 106329966461784542 145597336292626470) (.w4 142361117141569358 145139708628242414 85220786412659042 142360348322106186))) (.seq (.seq (.w4 143766623697965754 289428292049996619 44547991512228002 5840977283581690) (.w4 57633541231411202 207236108370248982 143200813312315458 142919720570130910)) (.seq (.w4 144330733256116778 168678855641862186 146582430025191374 109143367576133598) (.seq (.w4 143768255783439178 45955151754363626 150520661553385358 163048724752699582) (.w4 145597894674681678 147849234798543634 138979564859363438 58759226522666618)))))) (.seq (.seq (.seq (.seq (.w4 106330580776325190 145456598789460666 8694875692927982 148447394988236249) (.w4 160513061886431713 142924303241381850 62839552745604378 144330063280410698)) (.seq (.w4 163048759119253686 107461832081608742 42438114575189638 128705758235263510) (.w4 142360279575107818 196786458464161834 271414202797203802 176416479690426330))) (.seq (.seq (.w4 140105572096872414 44404595333465262 143486471575900074 146441795610808858) (.w4 18789749803913742 43422001305292654 107461832081606278 141233477830118986)) (.seq (.w4 8660503187754958 125189979586593015 146722579177344378 111682045455171830) (.w4 142360348322103830 145456401287549626 224371315397954542 64109321229897290)))) (.seq (.seq (.seq (.w4 122800272668691942 66503558360829870 42152555079470938 137996386675396430) (.w4 161078550188462154 142360348342421274 123501550652035502 299704816303968954)) (.seq (.w4 10491855694667154 70379521900786 33988728381178646 146863999630774286) (.w4 142923650390236258 133773136862450314 152352920456859730 18788461189596386))) (.seq (.seq (.w4 145459008317490414 101123164858159174 147285937066151002 146442216448791010) (.w4 120686165232914958 163048587299983402 44020797135065038 20479106347893525)) (.seq (.w4 142923160840249050 256361618120317350 142078714433963874 62840574944548478) (.seq (.w4 123501550561726390 55525541326032806 44406888809037830 137856808900694090) (.w4 128707712575803462 161078550188462778 142360348342421274 145597894674682286))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59041126590088419 45951878776685126 144612255518888118 169240152061805559) (.w4 88314945120044854 103658543990245438 66506286564052958 202595950385762294)) (.seq (.w4 156009110051423770 18788461189599466 71708454040309586 161078550182692998) (.w4 162626636856362778 43984178247173882 223284503046459462 137855649187041322))) (.seq (.seq (.w4 143486213894771226 71146423253371175 112774106518592282 209630767547358270) (.w4 268461095000281062 121670073520950222 109990863348765038 115339287511371866)) (.seq (.w4 63967200753290382 142360348322107558 152352770121732634 159247747548909638) (.w4 4578411666673730 168677807558950918 144328384083298131 207240171431858150)))) (.seq (.seq (.seq (.w4 229899182049529230 146442216656539718 145599745805849102 163048587280191526) (.w4 293547595188867770 197670189883265101 147003865026076842 106330941371521890)) (.seq (.w4 55525262175177606 145459008317490414 107461832081608526 128708876396073026) (.w4 64248628505547450 90709647287849442 211245880379166 142360348342419990))) (.seq (.seq (.w4 142922632579685219 62844694017544274 55104200845496254 52566214371116570) (.w4 64248628503452514 150100867373797858 50876741775200430 44403250954438186)) (.seq (.w4 137856808900694090 146582472973816346 162626636808134622 90710458883182634) (.seq (.w4 246686654355015454 3033657843191837 299705212403253618 152352770150440538) (.w4 146440636108574790 130677848302490126 64672279720691494 42719588595369770)))))) (.seq (.seq (.seq (.seq (.w4 59187593539421174 45956972607901686 52573795011593978 55521315106263222) (.w4 146720186690109446 168678855641864394 287038580842762190 93100436416303170)) (.seq (.w4 145600458798075870 145454206467114970 13026748630666222 147004676759160130) (.w4 164456159728833158 146446116356035126 137859183946306062 143486213894771226))) (.seq (.seq (.w4 145456637523202014 121672043858201582 38073921116642594 137434527635277122) (.w4 178249494606058458 84799252461324130 93103232421663366 65937469717945186)) (.seq (.w4 146442216656539718 212624514945550 223284502907650582 137855649187041322) (.seq (.w4 143486213894771226 136446440252409683 178811173124378654 178249494586003422) (.w4 93103232443942754 101269580158279266 111395687046777366 141232081971255530))))) (.seq (.seq (.seq (.w4 145457341866119150 146440636108574790 12314669953126926 12350287981512070) (.w4 164033290162346133 273527720830014014 172482255347450686 55104200751517774)) (.seq (.w4 44403414211956818 127444553973440938 111114212063514090 230323748156017758) (.w4 142360348322107566 287038580844597946 162626636856364014 55522491803045930))) (.seq (.seq (.w4 12318926147616774 144890135602172711 168677962418560606 55944003159953486) (.w4 35402863542731350 144049425824288782 255932164238905359 211180877061231898)) (.seq (.w4 148268256227954702 277190860787355762 159247747417051226 128708829151432770) (.seq (.w4 22420905169326778 234680249313985022 127446259000217622 277187398965200662) (.w4 55104200763708330 258183250 0 0))))))))
def a24 : List (Nat × Nat) := [(1204,3175498396009811730195755918926308265007315087456479707153),(480,1597481752746516917930007742606215214207477142640915865021758923554862),(1234,686066412654520133996820735995368641388567),(1054,340322414742106867737712527491739524677766),(133,156564564528606674764267592),(1586,347128062019594220414302734822576099475571),(1907,4827711195902571631148876518531211),(1185,66468539779319759097335192413461348398),(87,71031918953127502213120072),(1573,149916210557188325837906065),(1225,4766906060375837849528259626729519),(468,46040602430612479170765471357729010752951461158917),(1969,3184570732434840151709119847040229733323875267556349326459814514482745520981111813353866431572533252109245460378322936186744907238812564265128706054)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 44403414211960517 133074053507654058 76916127736860138 143486454395635678) (.w4 145457170091937742 159247747548909638 17385523107008578 212800644514450)) (.seq (.w4 138134220764545558 177088209554576166 55104200763836242 44403414211961258) (.w4 146441941651099562 10735540401148430 194997410100741526 137434518961062906))) (.seq (.seq (.w4 109144097786502762 121107471537999954 148271249823698670 127724186409701486) (.w4 143487132920645410 145457170091937742 159247747548909638 17385523107008578)) (.seq (.w4 18788461189596582 161040424766476286 17419049530891338 247066205106802765) (.w4 143486072027415014 145456959633298106 148271455973608430 99720737587892039)))) (.seq (.seq (.seq (.w4 133778797630266974 294216454720523666 141234658871025830 156153004433412078) (.w4 164315984937684814 123500425374796750 82266209581862918 84690727149963622)) (.seq (.w4 54645645354016457 141375289101452702 84657801894894446 64953123355560454) (.w4 143483830091188006 144049026397573658 123500425374796750 83989573836541958))) (.seq (.seq (.w4 108020444072972277 300827006312448722 21041102795120610 492591964029854) (.w4 10203792185556994 243971212792103134 101123190545129090 143204756065425386)) (.seq (.w4 80575942322226966 90708075184457950 109994123468541282 44405239674114138) (.seq (.w4 224411236029501514 125893563956006606 111819587480653214 123499965694020638) (.w4 150379559072762830 143486179518517438 163049527909879758 145456401281126738)))))) (.seq (.seq (.seq (.seq (.w4 287038580851020306 162626636856364014 18788461189599274 50920808002818046) (.w4 84937829503928853 123499953066805558 145455430601478150 3838334046374894)) (.seq (.w4 234680214953066522 2463638451853834 958999666692526 25830244816982105) (.w4 174024711249135954 143486072004612102 164456194143752890 55521078743601582))) (.seq (.seq (.w4 12318926147616774 146579646885070066 162626636808134622 127160162691517806) (.w4 111822782947855926 128040373307510702 303788463742720261 142639843295957282)) (.seq (.w4 13722358293663718 161081213118777122 234684256517823966 128005132991794574) (.w4 127160390419549770 143486179482078538 156012481718587342 159249435339198806)))) (.seq (.seq (.seq (.w4 144045392710008962 50880937851421022 146440636108574790 128044951745663502) (.w4 144329543514920505 25826061538496586 147286297835673346 91270247770823046)) (.seq (.w4 50880937929149470 211245830443006 168678224286908950 146582533099164186) (.w4 146442216489295838 224371315397956110 64109321229897290 141233817127554534))) (.seq (.seq (.w4 145140550467523126 155029419515123146 129834703267499186 10351118424147822) (.w4 212426975806226 42995437988282370 136168014801472910 130396966045683126)) (.seq (.w4 150382582654896954 146442216656539718 133774893268406798 164315495206031442) (.seq (.w4 163048587315711906 145452767726997454 185529147317881838 234259832371482510) (.w4 79169198954057758 143204674435619886 226526168062826330 43840571593392718))))))) (.seq (.seq (.seq (.seq (.seq (.w4 70375226933490 122091083264884866 146582683434291298 128142103898824670) (.w4 146720397262917338 163048587311256126 145452767726997454 64109235306040302)) (.seq (.w4 144326369617053466 146441692560297398 146829194151924238 16261328285671114) (.w4 4714738093064218 351850184771118 42574385176838146 188806502653297842))) (.seq (.seq (.w4 123501550523060606 44548274973118374 162626636975378502 140812871610466882) (.w4 137855649187041322 143486213894771226 63967144933917206 142887629789663174)) (.seq (.w4 14430529754701966 234541371606630790 353804377851686 42573156800991714) (.w4 143487631295451226 44548274971807694 145597894674681798 132187753858797394)))) (.seq (.seq (.seq (.w4 1657988471917810 90991216625261873 49473262480199994 171915246565002190) (.w4 1622851289417582 10345624927803686 211129895159006 4433370474414082)) (.seq (.w4 147849247789089990 132930451141496930 149960361599895326 142075853983781042) (.w4 162626636975378502 147004389072896578 140812871610467762 142360945319415850))) (.seq (.seq (.w4 107457511225495534 53697164111483578 53727895580906262 68473175522085369) (.w4 253826303112449462 53695722035939530 300830343597334118 352687728951794)) (.seq (.w4 127440353358970902 90850036698516690 4574125142248462 42997267699533614) (.seq (.w4 111115650955939214 136170535950027870 133775550593964266 20338132719832634) (.w4 146582743555706706 162626636856369118 18792751963246666 137855649187041322)))))) (.seq (.seq (.seq (.seq (.w4 143486213894771226 127863531246292934 152355179577019486 107879380212419779) (.w4 76359152050701570 66641616935394170 224272950982807354 108581319560072402)) (.seq (.w4 140812506529991130 146582429933044246 145597894674685918 145455443486511102) (.w4 168677807673248750 144856769073711178 146864974573410770 297028558717521926))) (.seq (.seq (.w4 150241454338679222 51162580389531646 54817395596132850 74662953672315350) (.w4 88736951474524134 138982579882364098 150804812294986362 5136941994280310)) (.seq (.w4 140812871610468090 168678855641862182 44544727310602190 295200161300156486) (.w4 150101120521012674 4573974839758674 142078220383354894 27694544129036354)))) (.seq (.seq (.seq (.w4 142925991319378433 42999814693130406 10344340685652210 142078220383092742) (.w4 247492042366425991 64953063224839190 238904238049658670 144049580364989202)) (.seq (.w4 58765179339869138 141239340391927990 297027845847715558 247913271316908234) (.w4 50455890670977038 295198799532982294 122089910734882242 146723042965655730))) (.seq (.seq (.w4 137852943353319998 42999681544294938 146441829974476018 145460953936630286) (.w4 77864809812265966 64253541884299450 134194988445670974 303790933185466446)) (.seq (.w4 140252472858708170 44547725324518774 493893455121362 5136941994279050) (.seq (.w4 212689202906874 146441692516909186 137997688055075342 164315495425577030) (.w4 145456637376401314 168678855641861102 4558798 0))))))))
def a25 : List (Nat × Nat) := [(123,11318215979289180774293685702631558),(1004,18595466581106895626423),(753,581893481097344444569997639726),(133,8670888512196639817800),(1167,347128062039960812359215320097423222685811),(11,1262776220732508725019583979679),(381,2157907879545667236359953831226156293490883177798640418824),(980,71031918822523110871859245),(816,5111766450807235412084454348439644),(34,319899323505681588293227833407833574195205)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 173142444432883849 145171696625582606 18652323699953842 147567833079415710) (.w4 63826788756324594 168258640302250630 79174108137983566 140105941374537694)) (.seq (.w4 212689202905226 122089906443976706 143486179517993130 145456401292791758) (.w4 146440636108574790 142075068008436238 51901319088771070 224127244172464833))) (.seq (.seq (.w4 78045609734641494 103655576375726370 149960069525344222 144053579053993914) (.w4 128707712443943890 168678190008044786 353430986231782 150378579861636282)) (.seq (.w4 113226623077650602 64248628505675962 146442216526385634 143486845233467918) (.seq (.w4 97604202427682766 123499940179679358 154321037750898518 34414677515903418) (.w4 127017501049035386 90848447596531014 52004466955329734 128707991616554638))))) (.seq (.seq (.seq (.w4 228487323142129458 147283080941476242 150523333108372726 156153004433019070) (.w4 159253227796369938 164315495309709378 137856813005213602 144049198183420442)) (.seq (.w4 168678250022244178 220575423266230310 133355618737262154 109145334682553886) (.seq (.w4 143767113250442182 138275344690253830 143203643684488642 162767670694449070) (.w4 140812871610470634 107457511343587862 142361117141569358 11580308925386734)))) (.seq (.seq (.w4 106052833698840738 45955177504645282 147001945282250354 16401107908362738) (.w4 355011270607090 53832091443593238 5137062255330802 190211961818906754)) (.seq (.w4 147567768541532278 150804803789983906 164315495306563778 137856808710246306) (.seq (.w4 143486213894771226 137293631240209650 287038580721911106 146442005937982446) (.w4 295623430195450382 24985442087899331 244539166485055342 295199654291375866)))))) (.seq (.seq (.seq (.seq (.w4 64248001364952870 42578005817622538 188806502623806642 137289838652100802) (.w4 44547626414051562 146582683434422214 162626636856369118 18792751963246666)) (.seq (.w4 137855649187041322 143486213894771226 268605628105334994 141373278943383510) (.seq (.w4 38499771296193622 149116757103808542 138135449053366178 164315495199608774) (.w4 137856808710246306 146579539506434746 234679845684453342 43840429981374866)))) (.seq (.seq (.w4 353366326181890 101262785563526330 64248628446431102 161075998954819110) (.w4 162626636856365146 142360348342423594 215403211006779602 144048498018947386)) (.seq (.w4 144331386091146678 162767670681079986 18792751963246666 142078701515247654) (.seq (.w4 168678190008045130 188800639856608650 64391461926668254 64811595626383138) (.w4 161076024725408866 162626636856365146 142360348342423594 142920321992001323))))) (.seq (.seq (.seq (.w4 70022417617194818 68754482889430998 69455919874508562 49893026672347102) (.w4 2749296613328674 188806502623806650 164034561487474858 140812871610470830)) (.seq (.w4 163048587315577366 136590111300588218 146579539506433990 162626636808134622) (.seq (.w4 66894514268737578 149957114585880870 66788220134985906 38077936928196459) (.w4 492583368328638 150096623853441190 147602944229970098 255649963460333597)))) (.seq (.seq (.w4 120543177188900870 230320591377469002 147008499338904858 106330941538370030) (.w4 303927109510957958 54540172698914782 142078804634436162 140812871610467566)) (.seq (.w4 163048587315577366 47362543683310266 146440636108574790 145637137790079502) (.seq (.w4 255649963460333597 120543177188900870 230320591377469002 268460089843451162) (.w4 123505407417585746 147567661126192078 150382402268893150 4275)))))))
def a26 : List (Nat × Nat) := [(1009,8670888528140028182600),(2100,71031918691897280932601860),(1065,10425443296641727663661842956541962),(474,71334039817670599795515537),(1034,71031918691897280932749343),(1068,259752178620680962529257719335405767882817105817543324514030291652944729963405464461507813381)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 40 then (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f9c9f3106d20cc418482d9039203a3fe87ba0ea41ad231bc5470a88150a28e051a0a30145228485080a0713b625c44a9894d125e22b441587f20f9018cc29f053d0a7410e41e503680476042c0318019 else 0x287850eca1d1439287050dca1b1435286850cca191431286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd) else (if page < 3 then 0x28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d else (if page < 4 then 0x297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d else 0x29fa53f0a7d94fa29f253e0a7b94f629ea53d0a7994f229e253bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd))) else (if page < 7 then (if page < 6 then 0x2a7c54f4a9e153b2a7454e4a9c15372a6c54d4a9a15332a6454c4a97952e2a5a54b0a95952a2a5254a0a9395262a4a5490a9195222a425480a8f951e2a3a5470a8d951a2a325460a8b95162a2a5450a8995122a225440a87950e2a1a5430a85950a2a125420a8395062a0a5410a8195022a025400a7f94fe else 0x2afc55f4abe157b2af455e4abc15772aec55d4aba15732ae455c4ab8156f2adc55b4ab6156b2ad455a4ab415672acc5594ab215632ac45584ab0155f2abc5574aae155b2ab45564aac15572aac5554aaa15532aa45544aa8154f2a9c5534aa6154b2a945524aa415472a8c5514aa215432a845504aa0153f) else (if page < 8 then 0x2b7c56f4ade15bb2b7456e4adc15b72b6c56d4ada15b32b6456c4ad815af2b5c56b4ad615ab2b5456a4ad415a72b4c5694ad215a32b445684ad0159f2b3c5674ace159b2b345664acc15972b2c5654aca15932b245644ac8158f2b1c5634ac6158b2b145624ac415872b0c5614ac215832b045604ac0157f else (if page < 9 then 0x2bfc57f4afe15fb2bf457e4afc15f72bec57d4afa15f32be457c4af815ef2bdc57b4af615eb2bd457a4af415e72bcc5794af215e32bc45784af015df2bbc5774aee15db2bb45764aec15d72bac5754aea15d32ba45744ae815cf2b9c5734ae615cb2b945724ae415c72b8c5714ae215c32b845704ae015bf else 0x2c7c58f4b1e163b2c7458e4b1c16372c6c58d4b1a16332c6458c4b18162f2c5c58b4b16162b2c5458a4b1416272c4c5894b1216232c445884b10161f2c3c5874b0e161b2c345864b0c16172c2c5854b0a16132c245844b08160f2c1c5834b06160b2c145824b0416072c0c5814b0216032c045804b0015ff)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2cfc59f4b3e167b2cf459e4b3c16772cec59d4b3a16732ce459c4b38166f2cdc59b4b36166b2cd459a4b3416672ccc5994b3216632cc45984b30165f2cbc5974b2e165b2cb45964b2c16572cac5954b2a16532ca45944b28164f2c9c5934b26164b2c945924b2416472c8c5914b2216432c845904b20163f else 0x2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a84b50169f2d3c5a74b4e169b2d345a64b4c16972d2c5a54b4a16932d245a44b48168f2d1c5a34b46168b2d145a24b4416872d0c5a14b4216832d045a04b40167f) else (if page < 13 then 0x2dfc5bf4b7e16fb2df45be4b7c16f72dec5bd4b7a16f32de45bc4b7816ef2ddc5bb4b7616eb2dd45ba4b7416e72dcc5b94b7216e32dc45b84b7016df2dbc5b74b6e16db2db45b64b6c16d72dac5b54b6a16d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c72d8c5b14b6216c32d845b04b6016bf else (if page < 14 then 0x2e7c5cf4b9e173b2e745ce4b9c17372e6c5cd4b9a17332e645cc4b98172f2e5c5cb4b96172b2e545ca4b9417272e4c5c94b9217232e445c84b90171f2e3c5c74b8e171b2e345c64b8c17172e2c5c54b8a17132e245c44b88170f2e1c5c34b86170b2e145c24b8417072e0c5c14b8217032e045c04b8016ff else 0x2efc5df4bbe177b2ef45de4bbc17772eec5dd4bba17732ee45dc4bb8176f2edc5db4bb6176b2ed45da4bb417672ecc5d94bb217632ec45d84bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b2e945d24ba417472e8c5d14ba217432e845d04ba0173f))) else (if page < 17 then (if page < 16 then 0x2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b32f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f else 0x2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f32fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf) else (if page < 18 then 0x307e60f8c1e983c307660e8c1c9838306e60d8c1a9834306660c8c189830305e60b8c16982c305660a8c149828304e6098c12982430466088c109820303e6078c0e981c30366068c0c9818302e6058c0a981430266048c089810301e6038c06980c30166028c049807300c6014c02180330046004c0017ff else (if page < 19 then 0x30fe61f8c3e987c30f661e8c3c987830ee61d8c3a987430e661c8c38987030de61b8c36986c30d661a8c34986830ce6198c32986430c66188c30986030be6178c2e985c30b66168c2c985830ae6158c2a985430a66148c289850309e6138c26984c30966128c249848308e6118c22984430866108c209840 else 0x317e62f8c5e98bc317662e8c5c98b8316e62d8c5a98b4316662c8c5898b0315e62b8c5698ac315662a8c5498a8314e6298c5298a431466288c5098a0313e6278c4e989c31366268c4c9898312e6258c4a989431266248c489890311e6238c46988c31166228c449888310e6218c42988431066208c409880))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x31fe63f8c7e98fc31f663e8c7c98f831ee63d8c7a98f431e663c8c7898f031de63b8c7698ec31d663a8c7498e831ce6398c7298e431c66388c7098e031be6378c6e98dc31b66368c6c98d831ae6358c6a98d431a66348c6898d0319e6338c6698cc31966328c6498c8318e6318c6298c431866308c6098c0 else 0x327e64f8c9e993c327664e8c9c9938326e64d8c9a9934326664c8c989930325e64b8c96992c325664a8c949928324e6498c92992432466488c909920323e6478c8e991c32366468c8c9918322e6458c8a991432266448c889910321e6438c86990c32166428c849908320e6418c82990432066408c809900) else (if page < 23 then 0x32fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa995432a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866508ca09940 else (if page < 24 then 0x337e66f8cde99bc337666e8cdc99b8336e66d8cda99b4336666c8cd899b0335e66b8cd699ac335666a8cd499a8334e6698cd299a433466688cd099a0333e6678cce999c33366668ccc9998332e6658cca999433266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc09980 else 0x33fe67f8cfe99fc33f667e8cfc99f833ee67d8cfa99f433e667c8cf899f033de67b8cf699ec33d667a8cf499e833ce6798cf299e433c66788cf099e033be6778cee99dc33b66768cec99d833ae6758cea99d433a66748ce899d0339e6738ce699cc33966728ce499c8338e6718ce299c433866708ce099c0))) else (if page < 27 then (if page < 26 then 0x347e68f8d1e9a3c347668e8d1c9a38346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066808d009a00 else 0x34fe69f8d3e9a7c34f669e8d3c9a7834ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40) else (if page < 28 then 0x357e6af8d5e9abc35766ae8d5c9ab8356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a80 else (if page < 29 then 0x36006bfcd7f1afd35f86becd7d1af935f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b78d6e9adc35b66b68d6c9ad835ae6b58d6a9ad435a66b48d689ad0359e6b38d669acc35966b28d649ac8358e6b18d629ac435866b08d609ac0 else 0x36826d00d9f9b3e367a6cf0d9d9b3a36726ce0d9b9b36366a6cd0d999b3236626cc0d979b2e365a6cb0d951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b01)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x37046e04dc01b7f36fc6df4dbe1b7b36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6e36da6db0db59b6a36d26da0db39b6636ca6d90db19b6236c26d80daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b46368a6d10da19b42 else 0x37846f04de01bbf377c6ef4dde1bbb37746ee4ddc1bb7376c6ed4dda1bb337646ec4dd81baf375c6eb4dd61bab37546ea4dd41ba7374c6e94dd21ba337446e84dd01b9f373c6e74dce1b9b37346e64dcc1b97372c6e54dca1b9337246e44dc81b8f371c6e34dc61b8b37146e24dc41b87370c6e14dc21b83) else (if page < 33 then 0x3808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfa9bf437e46fc4df81bef37dc6fb4df61beb37d46fa4df41be737cc6f94df21be337c46f84df01bdf37bc6f74dee1bdb37b46f64dec1bd737ac6f54dea1bd337a46f44de81bcf379c6f34de61bcb37946f24de41bc7378c6f14de21bc3 else (if page < 34 then 0x388c7114e221c4338847104e201c3f387a70f0e1d9c3a387270e0e1b9c36386a70d0e199c32386270c0e179c2e385a70b0e159c2a385270a0e139c26384a7090e119c2238427080e0f9c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c05 else 0x3910721ce431c8539087208e409c8038fe71f8e3e9c7c38f671e8e3c9c7838ee71d8e3a9c7438e671c8e389c7038de71b8e369c6c38d671a8e349c6838ce7198e329c6438c67188e309c6038be7178e2e9c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47))) else (if page < 37 then (if page < 36 then 0x3990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c913920723ce471c8d3918722ce451c89 else 0x3a147424e841d073a0c7414e821d033a047404e801cff39fc73f4e7e1cfb39f473e4e7c1cf739ec73d4e7a1cf339e473c4e781cef39dc73b4e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6b9cd639a8734ce691cd139a0733ce671ccd3998732ce651cc9) else (if page < 38 then 0x3a947524ea41d473a8c7514ea21d433a847504ea01d3f3a7c74f4e9e1d3b3a7474e4e9c1d373a6c74d4e9a1d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d273a4c7494e921d233a447484e901d1f3a3c7474e8e1d1b3a347464e8c1d173a2c7454e8a1d133a247444e881d0f3a1c7434e861d0b else (if page < 39 then 0x3b147624ec41d873b0c7614ec21d833b047604ec01d7f3afc75f4ebe1d7b3af475e4ebc1d773aec75d4eba1d733ae475c4eb81d6f3adc75b4eb61d6b3ad475a4eb41d673acc7594eb21d633ac47584eb01d5f3abc7574eae1d5b3ab47564eac1d573aac7554eaa1d533aa47544ea81d4f3a9c7534ea61d4b else 0x3b98772cee51dc93b8e7718ee29dc43b867708ee09dc03b7e76f8ede9dbc3b7676e8edc9db83b6e76d8eda9db43b6676c8ed89db03b5e76b8ed69dac3b5676a8ed49da83b4c7694ed21da33b447684ed01d9f3b3c7674ece1d9b3b347664ecc1d973b2c7654eca1d933b247644ec81d8f3b1c7634ec61d8b)))))) else (if page < 60 then (if page < 50 then (if page < 45 then (if page < 42 then (if page < 41 then 0x3c1c7834f061e0b3c147824f041e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bca7790ef19de23bc27780eef1ddd3bb8776ceed1dd93bb0775ceeb1dd53ba8774cee91dd13ba0773cee71dcd else 0x3c9e7938f269e4c3c967928f249e483c8e7918f229e443c867908f209e403c7e78f8f1e9e3c3c7678e8f1c9e383c6e78d8f1a9e343c6678c8f189e303c5e78b8f169e2c3c5678a8f149e283c4e7898f129e243c467888f109e203c3e7878f0e9e1b3c347864f0c1e173c2c7854f0a1e133c247844f081e0f) else (if page < 43 then 0x3d207a3cf471e8d3d187a2cf451e893d107a1cf431e853d087a0cf411e813d0079fcf3e9e7c3cf679e8f3c9e783cee79d8f3a9e743ce679c8f389e703cde79b8f369e6c3cd679a8f349e683cce7998f329e643cc67988f309e603cbe7978f2e9e5c3cb67968f2c9e583cae7958f2a9e543ca67948f289e50 else (if page < 44 then 0x3da07b3cf671ecd3d987b2cf651ec93d907b1cf631ec53d887b0cf611ec13d807afcf5f1ebd3d787aecf5d1eb93d707adcf5b1eb53d687accf591eb13d607abcf571ead3d587aacf551ea93d507a9cf531ea53d487a8cf511ea13d407a7cf4f1e9d3d387a6cf4d1e993d307a5cf4b1e953d287a4cf491e91 else 0x3e227c40f879f0e3e1a7c30f859f0a3e127c20f839f063e0a7c0cf811f013e007bfcf7f1efd3df87becf7d1ef93df07bdcf7b1ef53de87bccf791ef13de07bbcf771eed3dd87bacf751ee93dd07b9cf731ee53dc87b8cf711ee13dc07b7cf6f1edd3db87b6cf6d1ed93db07b5cf6b1ed53da87b4cf691ed1))) else (if page < 47 then (if page < 46 then 0x3ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c80f8f9f1e3e3a7c70f8d9f1a3e327c60f8b9f163e2a7c50f899f12 else 0x3f267e48fc89f903f1e7e38fc69f8c3f167e28fc49f883f0e7e18fc29f843f067e08fc09f803efe7df8fbe9f7c3ef67de8fbc9f783eee7dd8fba9f743ee67dc8fb89f703ede7db8fb69f6c3ed67da8fb49f683ece7d98fb29f643ec67d88fb09f603ebe7d78fae9f5c3eb67d68fac9f583eae7d58faa9f53) else (if page < 48 then 0x3fa87f4cfe91fd13fa07f3cfe71fcd3f987f2cfe51fc93f907f1cfe31fc53f887f0cfe11fc13f807efcfdf1fbd3f787eecfdd1fb93f707edcfdb1fb53f687eccfd91fb13f607ebcfd71fad3f587eacfd51fa93f507e9cfd29fa43f467e88fd09fa03f3e7e78fce9f9c3f367e68fcc9f983f2e7e58fca9f94 else (if page < 49 then 0x402a8051009a01240228041007a00e401a8031005a00a40128021003a006400a8011001a00240028000fff9ffe3ffa7ff0ffd9ff93ff07fdcffb1ff53fe87fccff91ff13fe07fbcff71fed3fd87facff51fe93fd07f9cff31fe53fc87f8cff11fe13fc07f7cfef1fdd3fb87f6cfed1fd93fb07f5cfeb1fd5 else 0x40ac815502a205340a48145028204f409c8135025a04a40928121023a046408a8111021a0424082810101fa03e407a80f101da03a407280e101ba036406a80d1019a032406280c1017a02e405a80b1015a02a405280a1013a026404a8091011a0224042808100fa01e403a807100da01a4032806100ba016)))) else (if page < 55 then (if page < 52 then (if page < 51 then 0x412c825504a209341248245048208f411c8235046208b411482250442087410c8215042208341048205040207f40fc81f503e207b40f481e503c207740ec81d503a207340e481c5038206f40dc81b5036206b40d481a5034206740cc8195032206340c48185030205f40bc817502e205b40b4816502c2057 else 0x41ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097) else (if page < 53 then 0x422e845908aa11442268449088a110421e8439086a10c42168429084a108420e841908221034204840508020ff41fc83f507e20fb41f483e507c20f741ec83d507a20f341e483c507820ef41dc83b507620eb41d483a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d7 else (if page < 54 then 0x42ae85590aaa15442a685490a8a150429e85390a6a14c429685290a4a148428e85190a2a144428685090a0a140427e84f909ea13c427684e909ca138426e84d909aa134426684c9098a130425e84b9096a12c425684a9094a128424e8499092a12442468489090a120423e847908ea11c4236846908ca118 else 0x432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430e86190c2a184430686090c0a18042fe85f90bea17c42f685e90bca17842ee85d90baa17442e685c90b8a17042de85b90b6a16c42d685a90b4a16842ce85990b2a16442c685890b0a16042be85790aea15c42b685690aca158))) else (if page < 57 then (if page < 56 then 0x43b0875d0eb21d543a8874d0e921d143a0873d0e721cd4398872d0e521c94390871d0e321c54388870d0e0a1c0437e86f90dea1bc437686e90dca1b8436e86d90daa1b4436686c90d8a1b0435e86b90d6a1ac435686a90d4a1a8434e86990d2a1a4434686890d0a1a0433e86790cea19c433686690cca198 else 0x4432886110ba216442a8851109a21244228841107a20e441a8831105a20a44128821103a206440a8811101a202440288010ffa1fe43fa87f10fda1fa43f287e10fba1f643ea87d10f9a1f243e287c10f7a1ee43da87b10f5a1ea43d287a10f3a1e643ca87910f1a1e243c287810efa1de43b8876d0ed21d9) else (if page < 58 then 0x44b2896112ba25644aa8951129a25244a28941127a24e449a8931125a24a44928921123a246448a8911121a2424482890111fa23e447a88f111da23a447288e111ba236446a88d1119a232446288c1117a22e445a88b1115a22a445288a1113a226444a8891111a2224442888110fa21e443a887110da21a else (if page < 59 then 0x45348a6514c2297452c8a5514a229345248a45147a28e451a8a31145a28a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113da27a44f289e113ba27644ea89d1139a27244e289c1137a26e44da89b1135a26a44d289a1133a26644ca8991131a26244c2898112fa25e44ba897112da25a else 0x45b48b6516c22d745ac8b5516a22d345a48b4516822cf459c8b3516622cb45948b2516422c7458c8b1516222c345848b0516022bf457c8af515e22bb45748ae515c22b7456c8ad515a22b345648ac515822af455c8ab515622ab45548aa515422a7454c8a9515222a345448a85150229f453c8a7514e229b))))) else (if page < 70 then (if page < 65 then (if page < 62 then (if page < 61 then 0x46368c6918ca318462e8c5918aa31446268c49188a310461e8c39186a30c46168c29184a308460e8c19182230346048c0518022ff45fc8bf517e22fb45f48be517c22f745ec8bd517a22f345e48bc517822ef45dc8bb517622eb45d48ba517422e745cc8b9517222e345c48b8517022df45bc8b7516e22db else 0x46ba8d711ada35a46b28d611aba35646aa8d511a9a35246a28d411a7a34e469a8d311a5a34a46928d211a3a346468a8d111a1a34246828d0119fa33e467a8cf119da338466e8cd919aa33446668cc9198a330465e8cb9196a32c46568ca9194a328464e8c99192a32446468c89190a320463e8c7918ea31c) else (if page < 63 then 0x473c8e751ce239b47348e651cc2397472c8e551ca239247228e411c7a38e471a8e311c5a38a47128e211c3a386470a8e111c1a38247028e011bfa37e46fa8df11bda37a46f28de11bba37646ea8dd11b9a37246e28dc11b7a36e46da8db11b5a36a46d28da11b3a36646ca8d911b1a36246c28d811afa35e else (if page < 64 then 0x47bc8f751ee23db47b48f651ec23d747ac8f551ea23d347a48f451e823cf479c8f351e623cb47948f251e423c7478c8f151e223c347848f051e023bf477c8ef51de23bb47748ee51dc23b7476c8ed51da23b347648ec51d823af475c8eb51d623ab47548ea51d423a7474c8e951d223a347448e851d0239f else 0x483c907520e241b4834906520c2417482c905520a241348249045208240f481c9035206240b481490252042407480c901520224034804900520023ff47fc8ff51fe23fb47f48fe51fc23f747ec8fd51fa23f347e48fc51f823ef47dc8fb51f623eb47d48fa51f423e747cc8f951f223e347c48f851f023df))) else (if page < 67 then (if page < 66 then 0x48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f else 0x493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c247748ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f) else (if page < 68 then 0x49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f else (if page < 69 then 0x4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f749ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df else 0x4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c25374a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f)))) else (if page < 75 then (if page < 72 then (if page < 71 then 0x4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc25774aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f else 0x4bbc97752ee25db4bb497652ec25d74bac97552ea25d34ba497452e825cf4b9c97352e625cb4b9497252e425c74b8c97152e225c34b8497052e025bf4b7c96f52de25bb4b7496e52dc25b74b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f) else (if page < 73 then 0x4c3c987530e261b4c34986530c26174c2c985530a26134c249845308260f4c1c9835306260b4c14982530426074c0c981530226034c04980530025ff4bfc97f52fe25fb4bf497e52fc25f74bec97d52fa25f34be497c52f825ef4bdc97b52f625eb4bd497a52f425e74bcc97952f225e34bc497852f025df else (if page < 74 then 0x4cbc997532e265b4cb4996532c26574cac995532a26534ca49945328264f4c9c9935326264b4c94992532426474c8c991532226434c849905320263f4c7c98f531e263b4c7498e531c26374c6c98d531a26334c6498c5318262f4c5c98b5316262b4c5498a531426274c4c989531226234c449885310261f else 0x4d429a8134fa69e4d3a9a7134da69a4d329a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d340a6804cfe99f933ea67c4cf699e933ca6784cee99d933aa6734ce499c5338266f4cdc99b5336266b4cd499a533426674ccc999533226634cc49985330265f))) else (if page < 78 then (if page < 76 then 0x4dc69b8537026df4dbc9b7536e26db4db49b6536c26d74dac9b5536a26d34da49b4536826ce4d9a9b31365a6ca4d929b21363a6c64d8a9b11361a6c24d829b0135fa6be4d7a9af135da6ba4d729ae135ba6b64d6a9ad1359a6b24d629ac1357a6ae4d5a9ab1355a6aa4d529aa1353a6a64d4a9a91351a6a2 else (if page < 77 then 0x4e729ce139aa7344e669cc9398a7304e5e9cb9396a72c4e569ca9394a7284e4e9c9539227234e449c7538e271a4e329c6138ba7164e2a9c51387270d4e189c2d38427064e0a9c11381a7024e029bfd37f26fd4df89bed37ca6f84dee9bd937a26f34de29bc1377a6ee4dd89bad37526e94dd09b99372a6e4 else 0x5320aead6a4ab145ec6ae9d5f92bc1589ca39d5d8aed15692aedd700aeb6562ebf3163a2ea85582c0215d4ad175322bfbd751ace95b22c0b16782de457ccba7954f2ead51ccab55564a9845a64c0a581428845d44afe9469a74c4e969d293a4a7484e8e9d193a2a7444e869d093a0273f4e7c9cf539e273b)) else (if page < 79 then 0x5630a15d78fa8cf5fa8b4fd512aaf35ed2aaad78a2b0159faba6549ea8d65e54a1dd792a8615e46bd257932f915998bba180c2d6b603cb06941eaf5a5b4eb73575028465d30bf017b02f595b44b0a56d52a3b5316b1e97d029b75cb2bbdd5e72e5f5ec2aa897db2e3d57dcb14d6e1ab81591cb88d6f9abc4 else (if page < 80 then 0x561cc059642a84c5c8ebcd540d2b305148abdd6b92e855146bc6d7a0ae8a58f0b3cd46f2cb05d16a40d72a29135a90b2c5691301b6032c0756c7a95756aca26d7de2ebb4f86bc017a3ab8857fabded6fd2a8b5bb2b0ed6f6a7c15ff6b2b17aeac635a289ef963329ee52ccc02974ab0205abea731753ad75 else 0x2be1577ea63d5ef2fe9574cab9549927c05888a0e95d0a8305bb4bca16f3abd3590ea655634a7e151c0a30d5c8aab25e32a54d581aab057aebce147ca7f55ad2bec5548ae055a46b58d6592f8b5490bf9142d2f62538abc755f6a9c3)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10165 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10165)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 64, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg79 : ∀ i : Fin 64, wantedMask (5056+i.val)=outRhs (5056+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg80 : ∀ i : Fin 49, wantedMask (5120+i.val)=outRhs (5120+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331MidPacket).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331BankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5169) : wantedMask i=outRhs i := by
  by_cases he0_40 : i<2560
  · by_cases he0_20 : i<1280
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
  · by_cases he40_60 : i<3840
    · by_cases he40_50 : i<3200
      · by_cases he40_45 : i<2880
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
            · by_cases he48_49 : i<3136
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := outPg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
      · by_cases he50_55 : i<3520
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
            · by_cases he53_54 : i<3456
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
              · have h := outPg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
        · by_cases he55_57 : i<3648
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
    · by_cases he60_70 : i<4480
      · by_cases he60_65 : i<4160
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
        · by_cases he65_67 : i<4288
          · by_cases he65_66 : i<4224
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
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
      · by_cases he70_75 : i<4800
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
            · by_cases he73_74 : i<4736
              · have h := outPg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := outPg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2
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
