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
def prevDec (w : Nat) : Nat := (List.range 32).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x40410003fc0f603b80e903a00e703980dc03640d603540d203440cf03380cc032c0c502d80b202c40af02b80a1027c09a0254094024c0920244090023808d023008a0224087021807301bc06d01b006a01a0064018c05f017805d015c0560154054013c048006c01a00640180058014 else 0x6f41bc06e01b106981a3068419b064418f063818d063018b061018305dc16e05ac1690598164054014c052c14a052014505101430508141050013f04f813d04ec13a04e413804dc13504d013304c812f04b812d04b012a04a41270490111043c10c042c10a042410804181050410103) else (if page < 3 then 0x998264098c262098425f097825d096c25a0964258094824e090423d08f023b08e823908e0230083820b0828205080c202080420007fc1fe07f41fb07e81f907e01f707d01f307c81f107c01ee07b41eb07a81e907941e407881e107801d807581ca07241c707181c507101c207041be else 0xb882de0b742db0b5c2d60b542d30b482d10b402ce0b342cc0b2c2ca0b202c70b182c50b102c10afc2bd0ae82b70ad82b40ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7829d0a602970a582940a4c27c09c827009bc26e09b026a09a4268)) else (if page < 6 then (if page < 5 then 0x10e4420107841910583f90fa03e20f643d30f3c3ce0f243c40f0c3c20f043c00ef83b50eb83ab0ea839d0e703940e283890e203870e183780dd43730da83690da03620d783400cf833d0c9c3250c903060c143040c0c3020c043000bf82fd0bf02fb0be82f90bdc2f00bbc2ee0ba82e7 else 0x13e44ee13b44ec13ac4ea13a44e8139c4e613904e313884c813044be12ec4ba12e04b612d44b312c84b012bc4ae12b04ab124c490122c489122048311f847d11f047b11e847911e047611d047311c846e11a0461117845b116845911604561150451113444c112c445110c442110043e) else (if page < 7 then 0x160057f15f857d15f057815dc57615b456c15ac56a15a056715985641588561158055f157855d153854d1518541150053f14f853d14f053b14e853914e05371484520147c51e147451c146c518145c5161454513144850e143450c142c50a1424508141c5061414504140c50013fc4fc else (if page < 8 then 0x18005ff17f85fd17f05fb17e85f917e05f717d45f417cc5f217c05ee17b45eb17a85e917905e317785dd17645d8175c5d517485d117405c817145c4170c5c217045c016ec5b616d45b416cc5b216c45af16b45ac16ac5aa16a45a816985a1166c59a1664596165459416405851608581 else 0x1a7869a1a546941a4c6901a3868a1a246861a146841a0c67c19d467119c066a19a4668199c6661994663198065f197465a195865519506531948651193464c192c64a1924646191464418f863618d463318c863118c062f18b862a18a46271894621187861a1860617184860d1828609)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x1c8c7221c847201c7c71e1c7471c1c6c71a1c647181c5c7151c507131c487111c3c70c1c2c70a1c247081c1c7001bf46fb1bd46f01bbc6ee1bb46ec1b906e11b746db1b546d31b346cc1b206c71b146c41b006bf1af86bd1af06bb1ae86b91ae06b71ad46b11ab06a71a986a41a8069f else 0x1f3c7ce1f347cc1f2c7ca1f247c71f147c41f047bc1eec7b51ec87ac1e9c7a61e9479e1e587951e507931e447901e3c78e1e2c7891e187851e087801dfc77d1de07761db07631d847601d7c75e1d647561d5474c1d2c7431d047401ce87381cd07311cac72a1ca47281c9c7261c94724) else (if page < 12 then 0x2160854214c852214084f2120846211483420ac82a20a4828209c82620948242088821208081f2060816205080d2024807201880320087ff1ff47fc1fec7f91fe07f71fd47f41fcc7f11fc07ef1fb87ed1fb07ea1f9c7e61f907e21f6c7da1f647d81f5c7d61f547d41f4c7d21f447d0 else (if page < 13 then 0x23f48fa23e48f823cc8f123c08ef23b88ed23b08eb23a88e923a08e4238c8e1236c8da23648d8235c8d623548d4234c8d223408cf23388cd23308cb22f88bd22f08bb22e48b622b48ac22ac8aa22a48a82268896224888f223888d222c88a2224888221c88321d487321c887121c086f else 0x26a49a826949a0267c99e267499c266c99a26609962654994264c98825f497c25ec97525cc97225c497025bc96e25b096b25a8967257495c2568959255c9562554951254094f253494124f493824bc92e24b492c24ac92a247891d246c91a2464918245c9162450913244890d2410900))) else (if page < 16 then (if page < 15 then 0x2938a4a2920a472918a452910a432908a412900a3e28f4a3c28eca3a28e0a3728d4a3328c4a2f28b8a2c28a8a272844a10283ca0e2834a0c2828a0728189fb27b49ec27909e227849e0277c9de276c9d727589d527509d227409cf27389c8271c9c126e49b526c09ae26b49ac26ac9aa else 0x3304cbf3280b262c78aed2ba4ae72b8cae12b74adb2b54ad32b44ac82b00a8f2a38a8d2a30a8b2a24a882a1ca862a14a842a0ca8029fca7e29f4a7c29e4a7829dca7629d4a7429cca7229c4a7029bca6e29b0a6b29a8a6929a0a672994a64298ca622984a602978a5c296ca5a294ca51) else (if page < 17 then 0x39ace67397ce5b3964e573924e45390ce4138d8e3438c8e3038b8e2c38a8e263890e1c3868e183858e143848e103830e0a3810dfc37e8df837d8df43744dc93718d9d3664d97364cd91362cd85360cd693584d5e34e0d3434c0d2e34b0d2a34a0d243478d1c3468cfa33c8cef331ccc3 else (if page < 18 then 0x41ad066418505b4151052414104b4119044410103940750153fe8ff23fbcfd43f30fa83e80f743db0f693ce4f313cb8f143bf4ef53bc8eda3b54ecb3b24ec53b04ebd3aeceb93adceb33ac4eaf3ab4eab3a9cea53a90ea13a7ce9d3a58e893a14e833a04e7f39f4e7739cce7139bce6d else 0x47b91ea477d1da47451cd47151c146e11b146bd1a546891974655189461d17b45dd16c45a915f457915a4561150453514b452514044f913344c51264491119445d10c44290ff43f90f443c90e843990de43710d1433d0c743150be42f10b742d90b042bd0ad42a90a942990a5428106d))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x4df53734dc53664d9535c4d613544d293464cf53394cc132e4ca93224c8131e4c613154c3930a4c152ff4bf12f44bad2e34b692d34b2d2c94b012b94add2ae4a9d2a54a8129c4a4928d4a2527f49e126e49a125e4961254492924448fd23b48d92264871219485120b482120147ed1f6 else 0x51bd46e51b546c51ad46a51a5468519d466518145f517945d51714535149451514144f513944d51114435109441510143050bd42e50b542c50a942950994225075418505d415500d40250013fd4fed3fa4fe53f84fdd3f64fad3ea4fa53e84f9d3e64f913e34f893974e4d38a4e0937f) else (if page < 22 then 0x53e14f753d94f353c94ef53b14ea53a54e8539d4e653754dc536d4d753594d5534d4d253454d0533d4c953194c552f14bb52e94ad52a14a752954a4528d4a252854a0527d49e527549b5269495524d490523548b5229488521d484520d482520548051fd47e51f547c51e947751d1471 else (if page < 23 then 0x562d58155f957b55d157255b9566558155f556d5585559550553154b5525546550153f54f953654c553054b552a54a15265495524548d51d546d5195461517545951554515135449511544150f543950d543150b542550754195055411503540950154014ff53f94fd53f14fb53e94f9 else 0x5a856a05a7d6995a616975a5168f5a3568a5a1d6825a0567f59e566f5991662598165859556535949651592d64a59216475915644590d63758c562b58856195855613583d60e581d60257f15f457a95e4577d5d157195c056f55bb56c55ad569d5a3568959e56695995659595565158f))) else (if page < 26 then (if page < 25 then 0x5e0d77e5ded7795dd176d5d957645d8d7625d8575f5d7175b5d617555d517535d3974d5d2d7485d197445d097405cfd73d5cf173a5ce17365cd57325cc572f5cb172a5ca57255c7971b5c657125c457085c1d7045c016fe5bf16f95bdd6f55b896e15b696d75b516c35b016bb5abd6aa else 0x6195864618d85f6169856614d852614584e613184460f1831609d8266075816604180f603180b6021807601980260057ff5fe57f45fbd7ed5f9d7e65f617d75f557d45f4d7d05f3d7cc5f217c75f197bf5eed7b85edd7b65ecd7b05ebd7ac5e8579f5e7979c5e697955e4978e5e35788) else (if page < 27 then 0x663198b66299896621987661598365e597465b9967656d953654994d650d93764c59286499925649191d6451911643d908641d90063f98f463bd8ee63b58ea63a58e863858df63718d9635d8cb63198c162ed8ab62958986259890623d88d621187e61ed87661d587061b986b61a9868 else (if page < 28 then 0x6bd5af36bc1aef6bb9aea6ba5ae76b95ade6b71ad96b4dace6b35acb6b1dac56b0dabd6aedaba6ae5ab66ad1ab36ac9ab06aa9aa86a99aa36a85a9d6a71a9b6a61a966a4da8d6a2da8469f9a73699da5568fda3c68ada1c684da0d67e59f867c99cc672d9ca67259c266ed9b96691990 else 0x6e9dba66e95ba46e8dba16e81b9f6e79b9d6e6db996e61b966e1db816de1b736db9b6b6da1b676d99b656d8db5e6d75b5c6d6db5a6d61b556d41b4c6d01b3e6ce9b396ccdb316cb9b2c6cadb2a6c81b1f6c75b1c6c6db196c59b146c49b0d6c31b076c11b026bf9afc6bedaf96be1af7)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x7225c84720dc827205c8071e1c7371c5c6f7199c59715dc567121c477111c4070e9c3970c5c2f70b5c2c70a1c207071c1b7065c14704dc0f7039c037005bf66fd5bf46fc5bed6fadbe96f99be56f91be36f89be06f7dbde6f61bd66f29bc56f09bc16ef9bbc6eddbb56eb9bab6ea9ba8 else 0x77b9ded77a9de6778ddd2773ddcd772ddca7721dc076eddb676d1db176c1dab769dda5763dd8b75ddd66757dd587541d4e7515d3a74a5d28749dd267459d137439d0a7419d0173f5cf773d1cf373b9cec7395cdc7365cd67355cd27345ccd7325cc77315cc37305cbe7285c94723dc8d) else (if page < 32 then 0x7dbdf697d99f597d51f527d35f4b7d19f3d7cd5f347ccdf287c99f227c71f147c49f117c39f097c1df057bf9ef67b89edd7b65ece7b09ec17ab1e947a29e877a0de7479cde6d7991e5c7969e577941e477901e3f78ede327899e1f7855e147845e10783de0e7825e077819e057809df6 else (if page < 33 then 0x830e0c283020bd82f20a2828209f8276098825e092824608f823607b81da07581a2067819605b814e04d811a044810e03780da02a80a6027805e016805600f80360037fddff47fc1fe77f91fe37f89fe17f81fdf7f79fdc7f6dfd87f5dfd47f31fca7f21fc47ee5fb77eb9fad7e99f7b else 0x86b61ac86961a0867e19e866e196863618a8626187861a184860e182860217985de17385c616e85661588556154854e152854614c852a14984f613c84ea13884de12f8492121847611984621178456114844e112843e10b84120fe83d60f183b60eb83aa0e8839e0e383820dc836e0d3))) else (if page < 36 then (if page < 35 then 0x8b7a2d48a8a29f8a7a29d8a6e29a8a3628b8a262888a1e28289f227b89ea27689d227289b2267899a261897a25a8962257895224e8912243890623c88ea23888d623388c622e88b62298866217884620587fa1fb87d21ed87621d787561cc87261c887161bb86d61b486ce1b286c21ae else 0x8f523c68f0e3c28ef63b88ede3b08eaa39d8e7239b8e363878e0a3818dd236f8db23698d9e3668d8a3618d7a35b8d623568d4634d8d2a3448d0e3428d0233f8cf633a8cda3358cca32d8ca63278c9231f8c7a3198c523128c3230b8c223058c062ff8bf22f98be22f78bbe2ea8b922e0) else (if page < 37 then 0x9a3e6889a0a68199e2670996262997ae5dc96ea5b2968a596964a58a95fa55c956253c93a24d093364c393024be92f24b192c24a5928a49f925247e91f246e91b646b91864599162448910e44190f243990da42c90ae429908e41d905240d902a40290023fe8ff23f88fde3ed8f963d7 else (if page < 38 then 0x9d3a7189c5e7169c567149c4e7129c467109c3e70e9c3670c9c2e7099c227049c0e7029c067009bfe6fe9bf26f89bd26f39bc26ef9b866de9b666d89b5e6d29b426cf9b3a6cc9b2e6ca9b266c69b126c39b066b99ae26b59ad26b39aca6b09ab66a89a9e6a59a8a69f9a726999a62695 else 0x9df6778))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2434 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 64, refAt (2112+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg34 : ∀ i : Fin 64, refAt (2176+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg35 : ∀ i : Fin 64, refAt (2240+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg36 : ∀ i : Fin 64, refAt (2304+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg37 : ∀ i : Fin 64, refAt (2368+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg38 : ∀ i : Fin 2, refAt (2432+i.val)<10110 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2434) : refAt i<10110 := by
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
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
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
          · by_cases he27_28 : i<1792
            · have h := inPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := inPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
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
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := inPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := inPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5056, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) (i : Nat) (iok : i<2434) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 5056, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136586138642227713 48774630040740454 41024992888292666 182471803852227730) (.w4 23296218424608830 155730637457133534 58618957110387290 223707767662384594)) (.seq (.w4 341791425397591854 341228415192212974 327992854815221255 1618573462283666) (.w4 182753566590702626 136165836364031422 29494212610559838 30330511755116558))) (.seq (.seq (.w4 77197997975605506 182471726499694302 142923083466999870 309416120671083662) (.w4 196541691396818774 136733296956477958 339957341233030194 144047179480860783)) (.seq (.w4 79875364515414802 138419973523053846 38217544865481754 32018184752660494) (.w4 342493068202020906 342349728129029738 249183572318945942 342210897514926274)))) (.seq (.seq (.seq (.w4 58618957110383762 58055989980890786 107032665983224446 59042767296071294) (.w4 181204470685304458 194579527070324950 138566432067489638 187536867522053730)) (.seq (.w4 342248813659497974 229621770287911049 152772117754612002 36951981054955358) (.w4 53557282479219658 29485669932402054 32018184752660494 184582784573183122))) (.seq (.seq (.w4 196541691396819394 326022564544188934 151367397438067790 181486521173481498) (.w4 77197998035207559 217088286651519030 257201090824181686 156012284274738954)) (.seq (.w4 189508927388192974 181350688687592778 58761936571667494 181204470685304450) (.seq (.w4 194579527070324950 141375100189352538 341650666184314722 28474601433671154) (.w4 71006733680444866 139547007465230110 493481043238534 77204934234023434)))))) (.seq (.seq (.seq (.seq (.w4 182471726545309474 59042767295809142 181204470685304458 136454944379574486) (.w4 149543024007518678 138702372087731730 259565536027809178 148408525565790358)) (.seq (.w4 214980269488544118 36951981053775742 493747331212234 135742018348196114) (.w4 58760240079901842 59181924293609090 196541699987016790 136733296956477958))) (.seq (.seq (.w4 136446749583680562 198938506570832342 63411681134054614 194573810640031934) (.w4 341791412344521614 339956980456039918 190638966708741602 337569171802884990)) (.seq (.w4 142781529935649042 150803747406423562 232719218927931546 58761520025380350) (.w4 181204470685304450 194579527070324950 339960845778095974 57495492520120222)))) (.seq (.seq (.seq (.w4 342248817954334178 153053038647910905 143879320599729226 151789910239158154) (.w4 98737486641299702 328982518389215106 341508781962765042 61436352545620310)) (.seq (.w4 58760583656970378 181204470685304450 140677069030234326 341219795140677554) (.w4 155025691669106778 341785553956184666 339956980277774082 98735986617066990))) (.seq (.seq (.w4 341509499222298842 77900590089441274 6692686758874922 1619376652222746) (.w4 40743517911580674 274936522548511886 189225811660969470 58198209336644754)) (.seq (.w4 181204470685304434 138706744193259734 147291224193836514 150804576099575294) (.seq (.w4 182758059096745454 55521713606862270 12323766873817278 152357125396041722) (.w4 87048788818987242 303647691803789610 142781529945999106 155026906963316926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58618957130696534 59181924257303882 196541699987016790 136733296956477958) (.w4 339960845778101298 342213633582245346 222409683624465938 230043415642969374)) (.seq (.w4 58618957150358542 182753158550984146 187680130450006618 326024115027643370) (.w4 149084176528120022 136734460971655194 309415601143093462 261883008970728894))) (.seq (.seq (.w4 142501017269112765 142362654822703190 261846437281734366 274931935485428546) (.w4 223990402259028970 185290169986389206 108582655370531910 162346690794292870)) (.seq (.w4 326022564544189470 341650666447381082 338940324116112882 102531905416265874) (.w4 153621585013581118 58618957140003206 223707767662384594 339957362693050158)))) (.seq (.seq (.seq (.w4 55663348465375702 339108423448855762 339539578083810942 213570184408534870) (.w4 326023960370287762 191756582694884766 342207710720890122 143210824869415382)) (.seq (.w4 341219017940734158 302655975156908179 153619630855757438 115484354395315338) (.w4 144327271418236334 327007722595358522 88600994461459470 143202320796026586))) (.seq (.seq (.w4 151367947017064550 182612545748277718 66078022511039554 58761936601287106) (.w4 181204470685304450 138706744193259734 341650666447381082 339503274069534194)) (.seq (.w4 53980009359573942 25270769634583142 40744780677063122 70383813067474) (.seq (.w4 152208746890592998 213572151695184118 82267493786127202 339533878815951726) (.w4 185285359643198350 72412425078379590 162346690794292870 326022564544189470)))))) (.seq (.seq (.seq (.seq (.w4 57495557129573454 189508880281174678 292916283500859494 492622015833490) (.w4 195555897599000582 135751682193953866 152209966896420883 239753365926514694)) (.seq (.w4 252979859514527990 97885188875028770 162346690794292870 326022564544189470) (.w4 114214379708026722 253021194472460642 216813821326725389 147704378623332130))) (.seq (.seq (.w4 23302497854096994 135466624153920994 218499441202765958 492591951053634) (.w4 129409376858874610 107316039514922630 223990402333085566 182471726545311546)) (.seq (.w4 58618957149965670 223707767662384594 182753596790083374 342213577717650858) (.w4 341227306931130130 4685907205231826 274930788767171950 254383394731790094)))) (.seq (.seq (.seq (.w4 150101103460423902 162346690912261946 326022564544189470 339960845789631926) (.w4 23296197137475058 209247184173998518 41035086061438009 314763818926539726)) (.seq (.w4 219207698630250366 147008469274138846 209214396216840334 63548630491534550) (.w4 196541691396819994 136733296956477958 339960845737075762 135751751050012142))) (.seq (.seq (.w4 209251874243281558 135462527838261501 38078430855374118 492591951053270) (.w4 198096405117076622 85785153653247870 58198209222215302 181204470685304434)) (.seq (.w4 138706744193259734 23296197000500662 341644855358328986 342209587542032742) (.seq (.w4 341227307226043466 306316189520140379 38078430863106430 1618625041335658) (.w4 41166967327358986 195138495634150438 136941470 0))))))))
def a0 : List (Nat × Nat) := [(2431,87419563941923),(1860,73147649962049222115426339),(2157,932313849926017040),(2412,316932297315501115712053960733),(1540,97018068109682694525517841),(1486,932357831197073443),(1558,986402126237147171),(1044,30967171764762760070993304413770121543443877715985)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 135751738164973649 209210771135201942 303651505790330366 34279088682804706) (.w4 309842520873967998 48625964019680566 195560390268223530 341791416635037098)) (.seq (.w4 147282165985120018 339956980456036154 213393263207457206 331230070583789730) (.w4 86910048490428842 3452202497022326 72412120035041414 195138495516313222))) (.seq (.seq (.w4 23296196872310626 147282166251589942 189649557499225598 219345936241200554) (.w4 119703304967625174 59042767296857750 181204470685304458 88322723362052310)) (.seq (.w4 1477754380427642 341644855357809078 182758059152314522 31602881739072958) (.w4 306322133496565978 49194708168282006 4996182984820014 334608049541939322)))) (.seq (.seq (.seq (.w4 58618957128733838 223707767662384594 57495557116596014 150810649240076950) (.w4 342207697630995950 352344365405258 341224425269166122 51587085195650494)) (.seq (.w4 48774836460397058 42292811438163246 38216844485656590 147008696807130162) (.w4 23298438928865370 182753278831436214 341650666261783998 234794582733170162))) (.seq (.seq (.w4 153199939543172830 140392312827348410 47784635838964226 304634684044812902) (.w4 41870826582771050 493777384703110 185282056654094338 85785067750102086)) (.seq (.w4 162346690794292870 326022564544189470 140673083354977358 182752355558688354) (.seq (.w4 341785558486814914 194580021147013214 27797175637222846 148548803585180702) (.w4 234830916846292958 139542794003482138 218503341146444034 29063534785005094)))))) (.seq (.seq (.seq (.seq (.w4 184864259549893778 58618957157697926 252135438965216334 196541682806623202) (.w4 162350642236954838 34273897133315102 194574304320360542 329503172863136842)) (.seq (.w4 12318891904535606 234825174704390502 70860799019470 58759917955384718) (.w4 181204470685304450 57501213412235478 341644859623149898 34279686755649246))) (.seq (.seq (.w4 342207702109070818 303645698994540850 209251835487004146 139541221889744517) (.w4 121396131975988574 136732124456488854 210617944447195350 182752355370079262)) (.seq (.w4 194580008262111390 33435372480210366 207807742889493342 185282147068874622) (.w4 182898315617832750 138702324740724126 339956980318540082 30329949051069639)))) (.seq (.seq (.seq (.w4 139547561493336322 46795221358681734 71844354007554 185287288181826758) (.w4 182471803852230446 341222333640939734 154885838794069858 147432945225897034)) (.seq (.w4 339957341233291702 30329949099693883 297312709559517978 103241197770575554) (.w4 23715420268466414 246652556548309182 119701269261130754 59042767296857750))) (.seq (.seq (.w4 252137637936170634 138698575092583394 12320257744638146 148550302609117182) (.w4 182752355374009398 196541691396818774 136733296956477958 149683761496532018)) (.seq (.w4 324867417092068762 338263998774582922 11331066521257110 221386237345874) (.seq (.w4 51729408888996682 185285578519943234 184582784572134470 57495492520121422) (.w4 61723445443887454 154885967576764542 58618957110383690 223707767662384594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 309416120834133806 331226724800598174 209210474792419982 147432932518602226) (.w4 339957341233291702 336891979851826226 151927082925105801 37798295704249662)) (.seq (.w4 12319136712558982 148550302609117182 182752355374009398 196541691396818774) (.w4 136733296956477958 149683761496532018 23292756858438606 341650683505479494))) (.seq (.seq (.w4 342212469465228770 87161971058611610 140528819593349986 275081336064512258) (.w4 338272893599293062 25404003596830246 336855180536381518 12324638568416206)) (.seq (.w4 109988230799757310 23292756683067518 149678818038976326 303645857883164866) (.w4 57501690344580606 181486564126828002 58760583656969282 181204470685304450)))) (.seq (.seq (.seq (.w4 194579527070324950 339960845778228298 92255311467423203 225679114764098782) (.w4 131099957632633606 196541691396818954 121251073731662342 138143287451389098)) (.seq (.w4 207801442175356502 136732047133446450 138702324740724950 261954203551344062) (.w4 26674407735888094 16406077419622226 48624817259480126 59181924270146922))) (.seq (.seq (.w4 107038554457183642 223708235716953726 181204470805892910 145559232633048934) (.w4 302238392666891346 102528430881964050 339670780838618358 187821726739665238)) (.seq (.w4 48632775964433522 120686014865801858 162346690794292870 138566006704904406) (.seq (.w4 121249579077146466 154891048565673130 129130861264442442 341228415192207706) (.w4 48661723990658842 137575660159310753 214699116688773246 149683151676318446)))))) (.seq (.seq (.seq (.seq (.w4 289717725526820198 58618957170938938 25409080392095158 155729512049087702) (.w4 111117970277081690 162346690794555022 182752355434434134 181205943884386094)) (.seq (.w4 40751893227442022 194574347516056722 335977054378993086 21885291602969882) (.w4 210619215623819458 58337473581882366 326022564544189906 154885838794068486))) (.seq (.seq (.w4 156298423449228362 214740636322960794 275081787149327057 145597430827253970) (.w4 247348508825947862 58761520067190926 11194572581832322 155729511959822494)) (.seq (.w4 154887329155588698 111116479942956106 162346690794555022 139545392473379870) (.w4 326024046137515654 332960087751331838 54682138790533841 135600641153508482)))) (.seq (.seq (.seq (.w4 4856609435091998 49048502898589710 194575116180460946 11194585466738102) (.w4 40751893149057102 56932542607599038 256216886097421042 332917885396389854)) (.seq (.w4 58618957161235814 309416120681698770 137440570672745846 20483856798130930) (.w4 274934942265841426 181205943848600710 182753566565928806 48666813576717758))) (.seq (.seq (.w4 13304191898292265 136593087713444198 118574321289069926 253679947732813446) (.w4 341222810184914706 189649918387622218 182753566565930194 59042767370917730)) (.seq (.w4 181204470685304458 274934942089550038 326024046416168070 332952077698368871) (.seq (.w4 4443236009706009 332918890449272858 260013469754134686 290419557625303262) (.w4 29331694 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2424,8389533731),(1525,91281500223151332957601827),(345,155354568721273474372845603),(2365,145079400379498799543083153),(223,147774133904934283315807833897053230025304266268420480976544503939933951205291219249381360486884213052823770482638883)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 34270611383455837 182193519943688946 58761519989462082 114071434601105026) (.w4 187538490990072138 196541699987016790 207802842317787654 223706410471723314)) (.seq (.w4 326022624634148706 341228415192207706 132649099912908638 289712726163661554) (.w4 132226810987614046 107038554382730886 309416120584832638 201612793906008410))) (.seq (.seq (.w4 194574304437409038 111116479942956106 162346690794555022 139545392473379870) (.w4 185291277951245958 33290966940230706 214740597532856514 33570390251873009)) (.seq (.w4 58618957171983286 111114053145529674 252137637861983886 196541682806623202) (.w4 162350642236954838 194574304391926814 330496667518178378 16262775554901378)))) (.seq (.seq (.seq (.w4 148557629570351894 255229851196919622 82544424757696858 29911284108824798) (.w4 334889073374856026 48629477498627038 156295322450726058 182191106238779722)) (.seq (.w4 58761902230279294 181204470685304450 194579527070324950 182893943314911078) (.w4 309417331893147038 274934941981287906 48665641239905414 193448258527891509))) (.seq (.seq (.w4 131102693655516530 162346690794292870 326022564544189470 258888965756327923) (.w4 141230935127294170 145459029762450262 300831112405263182 182471726573623766)) (.seq (.w4 106751173826119742 162346690793768566 326022564544189470 29071734001176422) (.seq (.w4 185282147068874622 194715896761487194 187539537896646078 223706410448130374) (.w4 258932168865424434 334885770545144661 139549120477992014 185291277951245958)))))) (.seq (.seq (.seq (.seq (.w4 153057741838918487 326025218752975118 147675363019789386 58761936655948178) (.w4 181204470685304450 309421317568272598 115482935914243518 230323735308603702)) (.seq (.w4 58618957171985838 111114053145529674 162346690794555022 326022564544189470) (.w4 198802077083571274 223952289956173334 33289018194466002 138416339883462062))) (.seq (.seq (.w4 223706410501481302 139549120466854962 185291277951245958 314763140304511831) (.w4 119699022754811566 59042767296857750 181204470685304458 198801651720984790)) (.seq (.w4 80152779774858774 123076868726786462 256495114197600574 58055990023231654) (.w4 58618957133973954 223707767662384594 138560290279722798 182752359714066270)))) (.seq (.seq (.seq (.w4 314726999306216026 33989149402801206 149534270804922458 189790299249907982) (.w4 131103668613092562 196541691396820654 136733296956477958 339960845778101298)) (.seq (.w4 91454596448194462 132232476127729493 162346690794292870 326022564544189470) (.w4 210236998012440930 136730612505322537 181204470805895382 38184985808539494))) (.seq (.seq (.w4 13300820355908974 152208429330798618 188242131102010110 31740532188451874) (.w4 97887430935777334 114074883424850126 232719811777204578 196541691396820622)) (.seq (.w4 136733296956477958 135466826125911090 18929748399165334 140534355774734342) (.seq (.w4 108584540860914518 196541691396819994 136733296956477958 109152296883266610) (.w4 130538098722243939 31737783415546922 63409331750244406 33851985324347638))))))) (.seq (.seq (.seq (.seq (.seq (.w4 210192531959645134 114074883424846466 193450779618642974 181344477931312498) (.w4 58761902241551398 181204470685304450 309421317568272598 91454596448200126)) (.seq (.w4 157284084255232245 48489805083774678 63409331778552710 193172616007061314) (.w4 150097220774860154 131104072237652482 162346690794292870 326022564544189470))) (.seq (.seq (.w4 115620010850453074 232473521172582754 232432581451653689 182330984758447910) (.w4 156573937084469418 131104072448025178 162346690794292870 326022564544189470)) (.seq (.w4 20027002126534226 182330984730395930 12033280996450875 339952646771381326) (.w4 339678291527570578 136167671216150470 77907054110906646 7393174259828438)))) (.seq (.seq (.seq (.w4 181350576833103618 58761519967441958 181204470685304450 194579527070324950) (.w4 5559472421277542 114071065082789966 275078523007078754 40753877542703206)) (.seq (.w4 38463054687573138 157275644626403350 136167804338116278 181343228132005790) (.w4 195419957734869726 193166418283266366 275073158485054842 308292003046822990))) (.seq (.seq (.w4 114074883424846466 131104072419578210 162346690794292870 326022564544189470) (.w4 147706783805932102 139549120593074638 185291277951245958 11224589983229410)) (.seq (.w4 38360309278769289 138277617019588662 308292003161506110 210193176389423206) (.seq (.w4 22591156485947974 156573937084469418 139549120513385050 185291277951245958) (.w4 131107383596491606 162346690794292870 326022564544189470 151367457269651919)))))) (.seq (.seq (.seq (.seq (.w4 326162653407678114 132228434609906418 162346690794292870 326022564544189470) (.w4 309416146480469366 13731934947485118 138278986935637958 235249341171829610)) (.seq (.w4 152777508100443862 232428303755840354 114074883424846466 182612425423130978) (.w4 58055990085358630 196541691396820622 136733296956477958 20481597663683634))) (.seq (.seq (.w4 318280619737940690 274934942007502306 232468801031963782 18226662285312537) (.w4 138278750705621662 182192424913538686 58761520020395074 181204470685304450)) (.seq (.w4 138706744193259734 309416099233864894 11234189360042138 79875428988684701) (.seq (.w4 16537211360710550 38210234531381786 31314926565131318 123078062686933210) (.w4 182471713615841598 58761584413968834 181204470685304450 138566006704904406))))) (.seq (.seq (.seq (.w4 339956980276596566 150801621098208307 155454921933921330 182467890977378006) (.w4 91409773947458622 22597809511015770 258892406098170010 219490526534767890)) (.seq (.w4 196541691396820622 223989435930186246 139548046858459598 48630456589164166) (.w4 11234189360041774 103094567466242137 283381480542247410 115479157427605694))) (.seq (.seq (.w4 11198236322368930 155029230542717570 223989435938182422 318280619713304670) (.w4 118575334746692798 196541691396820654 136733296956477958 341227483173299250)) (.seq (.w4 40751893227438662 253786361034253758 153903141643029234 162346690956431670) (.seq (.w4 326022564544189470 339960845778095974 98590091866184143 223988426589933286) (.w4 58761902366856402 232468100818732674 0 0))))))))
def a2 : List (Nat × Nat) := [(1532,76472601803399258425286684),(1839,1135026966757343267),(1525,981898530702966819),(2261,18964185255159188168739),(1822,5132048863735580678417268545142819),(1493,9335146989818689339427),(649,65894094963279062863700003),(52,10425549763715165906812234253967374),(345,282582072172579),(1651,344401980985796690479943006654769553235972)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136733296956479949 232473521172587570 207802382752619945 210618378080293146) (.w4 58618957170940366 223707767662384594 138702732870094638 232473521172583498)) (.seq (.w4 335307931475059441 182471726500089774 152462039633696982 151928917151523394) (.w4 130400968902773658 145593166028151678 279718126853361758 114071829741768054))) (.seq (.seq (.w4 155730731849553682 182613318794416434 58618957170938946 92114457856773634) (.w4 107032665983224446 162346690794030718 326022564544189470 309416945293399450)) (.seq (.w4 267229564691228094 28503565540726613 146016086920995666 156579365921034410) (.w4 187539538854088998 58761902320325702 181204470685304450 309421317568272598)))) (.seq (.seq (.seq (.w4 291999362625250750 34977868179907313 77626433738703834 191340361656635226) (.w4 155027040174542566 267196673887115734 58761936620558798 181204470685304450)) (.seq (.w4 138706744193259734 139551594485978186 267198022380461483 40751893227439462) (.w4 339957341087138618 255519309343991266 58761936682689118 59181924293609090))) (.seq (.seq (.w4 196541699987016790 187537421423809030 309416154991893694 182752376890529878) (.w4 339957341060146226 255548267250258298 136734963553603689 156294557978530170)) (.seq (.w4 339960845753980314 136167830192432599 182471726399685426 196541691396820102) (.seq (.w4 136733296956477958 41024988620334130 185291278043258502 329255897593453995) (.w4 140673074765431430 146156102874202619 150385696729927598 182613911398580730)))))) (.seq (.seq (.seq (.seq (.w4 58618957161239618 4298023316428242 109143406130824542 157424830191966294) (.w4 29347041361991894 139549609961127946 153756773576414354 156298423450279102)) (.seq (.w4 182758041922508186 282675618946852286 305752805616714354 34980956136473882) (.w4 182330984761856274 196541691396820266 136733296956477958 113224793293136946))) (.seq (.seq (.w4 156855442077978950 41165730395660890 156296881540898438 185291278231082394) (.w4 22034043502891283 45960120783146938 182330984761856214 196541691396820266)) (.seq (.w4 136733296956477958 113224793293136946 156855442077978950 41165730395660890) (.w4 156296881540898438 185291278231082394 150387350142491643 70499944700298)))) (.seq (.seq (.seq (.w4 219208312663377254 58761343951246550 181204470685304450 115062846149564630) (.w4 258889885030355306 194574347382624582 251961975036257726 153762391286023150)) (.seq (.w4 341222758777038294 115061523459120223 151088787012914326 150664087777251534) (.w4 136446062292832438 58618957159276262 223707767662384594 182753566725312302))) (.seq (.seq (.w4 329228797467370074 149678603228873350 291546329498722866 58761902249152230) (.w4 181204470685304450 194579527070324950 71844196459966 232433745284105574)) (.seq (.w4 226209226575387742 155729305981881718 58761584497598558 181204470685304450) (.seq (.w4 194579527070324950 129273166544446042 291580689331067342 300831112390974393) (.w4 232430970763812958 196541674216426458 136733296956477958 309416945293403186))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291580689331070398 153056114051981873 291542382343033094 162346690866775010) (.w4 326022564544189470 339960845778097562 340841425810693986 147427026834629169)) (.seq (.w4 223707767662384594 339957341218213678 109148499031461606 196541691396820266) (.w4 136733296956477958 219103459778831410 22739414687092777 287882894202049806))) (.seq (.seq (.w4 341928413272019202 153758074919000814 182190212847570662 118573599633380418) (.w4 111114035965134978 162346690794555022 326022564544189470 339960845737072026)) (.seq (.w4 137431641290244630 22737253212460242 149824524830711518 107320351535467946) (.w4 153340329207733082 232292002826624738 182190333175076054 58760240099562562)))) (.seq (.seq (.seq (.w4 181204470685304450 194579527070324950 18798829477105510 252666065932451842) (.w4 266354340404729146 63406333827686070 320534360772906198 58760240120142294)) (.seq (.w4 181204470685304450 194579527070324950 339960845778095974 230601001291259575) (.w4 285633422173736142 291543490368577994 187680529781820146 97886159726386870))) (.seq (.seq (.w4 162346690794292870 326022564544189470 138425694579135898 340841425810693986) (.w4 142641578370737253 230039984103038662 215265506881381882 340800529037463838)) (.seq (.w4 182190212913897314 58761215125558310 181204470685304450 194579527070324950) (.seq (.w4 341228415299163210 71844082942074 327821422505166182 277186836391330298) (.w4 342069485710811442 154184487875185694 181345908213747990 108584540860257338)))))) (.seq (.seq (.seq (.seq (.w4 162346690794292870 326022564544189470 339960845778097562 71844082942074) (.w4 307973163154605414 181204470685309322 339961352541378774 306181030147755750)) (.seq (.w4 150103019015053290 193168106416315850 66081789312050646 196541691396820622) (.w4 136733296956477958 4302906859660338 340835176440594434 296753938644672433))) (.seq (.seq (.w4 145597065740355754 22738448376079502 74244593702207994 58618957116280462) (.w4 223707767662384594 341222333640937262 71844082942074 134196676344874342)) (.seq (.w4 22774663416188894 96056542068678481 284932822748830506 58484503356315978) (.seq (.w4 87893797815649914 119699005574417922 339955635867682454 266770608739259602) (.w4 114071451731168030 196541691396820622 136733296956477958 84660335074714674))))) (.seq (.seq (.seq (.w4 188666151731273874 329256060667764066 22733672349632978 58200601731338206) (.w4 63546594584233586 58479692788860550 223707192168613498 140673057707069230)) (.seq (.w4 71844107724258 136453892113237350 340802255595965610 138702324782534614) (.w4 29344647885333950 41029197667696650 292812735013523498 139829040625161522))) (.seq (.seq (.w4 109994132003824514 153193449795160250 185284384615769558 66079487210624070) (.w4 116886102711142462 58198363841037958 181204470685304434 194579527070324950)) (.seq (.w4 141519342371021402 142641608690442082 135460775592633815 109429635914736242) (.seq (.w4 108584540860912786 162346690794292870 48624804391752734 187539538773871774) (.w4 326023170130382198 22770226678797526 0 0))))))))
def a3 : List (Nat × Nat) := [(1651,9335034388828459106339),(345,34494881827),(1898,4564084441128308009779437641359395),(126,61150004978083442286185679041771855889),(1815,138546048925731),(2071,477901378903295834391019257891),(1092,626465669519790103156903665694),(1556,633893310308967773905177796643),(1650,5131957243477661020090976067411998),(2008,572019279378505763),(1013,7084337924065829847075),(2421,557134981583608818527530934303),(161,2821349194679638489656115861840542755209977891)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 223712612522459781 200343243152658222 145737803224785238 17812636283634486) (.w4 352739242745566 149818756724622478 219202896679341034 153341102306302810)) (.seq (.w4 187683841130959178 182612451148764370 58618957153899586 223707767662384594) (.w4 309417306245107502 48343900632196542 282679042920087554 291577244576587870))) (.seq (.seq (.w4 217791291414876121 100280024161259558 134202899912920922 182191780702916918) (.w4 58759801972921410 181204470685304450 194579527070324950 339960845778095974)) (.seq (.w4 287492988249113110 304347445048320001 77623813936716238 106049792870255450) (.w4 58618957120211678 223707767662384594 287466733417598766 257908535324154974)))) (.seq (.seq (.seq (.w4 219201758513007594 156575208435685598 187538430843883794 58761343937486826) (.w4 181204470685304450 194579527070324950 255519284890767206 153334187339845591)) (.seq (.w4 141660393362234750 219207969035718006 155734150733043934 131102620691272034) (.w4 162346690794292870 194579527151326238 48624804692037478 142645937873034334))) (.seq (.seq (.w4 187543078015143726 255096096353653974 58618957159271622 223707767662384594) (.w4 134203569943940910 100144340738086154 22029984758435206 191614702629225058)) (.seq (.w4 287460926529930522 274931939780526670 182330984761986942 58618957127289222) (.seq (.w4 223707767662384594 138702732870094638 136593537498719678 253687107614216158) (.w4 118577761498505018 111114035965136122 162346690794555022 326022564544189470)))))) (.seq (.seq (.seq (.seq (.w4 4302868017517978 114071898328072194 307867710994091750 232013938048697626) (.w4 281270706118529230 182471726545306226 58618957170938942 223707767662384594)) (.seq (.w4 141521919338417966 329220843045981990 140390212472734306 232436073327697898) (.w4 58761902275363442 181204470685304450 140673057707071702 48624804419282402))) (.seq (.seq (.w4 278312547456719966 339960845735235542 8941264011107710 130397451294543706) (.w4 135468248640196382 115059745168756666 219207969208340350 150662812240124846)) (.seq (.w4 114068406617839590 185286626638503294 131102620601488418 58761215060675882) (.w4 181204470685304450 194579527070324950 309417310406775882 70663267231166)))) (.seq (.seq (.seq (.w4 265681546830087526 149538020512960765 318005776043018994 153901045698987290) (.w4 265649111297626422 136732124524908502 326023956075189318 309416945293399450)) (.seq (.w4 283207638696535486 191340361631468442 153905125900488378 196547004515160374) (.w4 136733296956477958 182751861500879922 253864850631893594 147712182669217961))) (.seq (.seq (.w4 77619106674184246 118575334803055754 162346690794292870 4301936088781854) (.w4 253823541365112834 135749105324986042 185290852838875778 279690618852156862)) (.seq (.w4 336160413919546266 340665323553367350 131107014380166142 58618957171985850) (.seq (.w4 111114027374939106 162346690794555022 326022564544189470 140677494392819558) (.w4 132652828923078114 329157598667416306 94085963836099465 336014427862536030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 270857124142586090 268600775846596002 115482717995079902 329119317561117726) (.w4 185145704460652218 120685838803078034 196541691396819994 136733296956477958)) (.seq (.w4 341228415192212530 282678991509857010 135750706077998174 310822795538539038) (.w4 104224590685868362 314767138854868182 136732124499615586 309417306245109974))) (.seq (.seq (.w4 126878867153462718 282710748431322530 151089212300397361 282680851109058678) (.w4 27237362168565538 244682412122243814 138277419266281698 182612451097644670)) (.seq (.w4 132225956356230798 58198801927702150 181204470685304434 48344063842002402) (.w4 255513138549686274 223986987735915438 156577145319789778 194574330207347762)))) (.seq (.seq (.seq (.w4 136733297104331354 210895510994985307 33571816139064118 149819735742153350) (.w4 130260064023809882 134903606477263046 182471692183085810 58761584448704142)) (.seq (.w4 181204470685304450 48344480766562206 255513138549686274 121248621236525998) (.w4 8093301255903318 139549609961127946 223712187178359006 309417306086511826))) (.seq (.seq (.w4 141657936670691118 33997875569729882 204288756071072086 306319337518991358) (.w4 18511135227452674 112382558942208430 122797502558708430 141652529122053342)) (.seq (.w4 47077039900008794 40884255399936006 121253736475067534 219202896679341034) (.seq (.w4 156575208408815838 182471803851052178 84235069820179590 162346690794292870) (.w4 326022564544189470 195419957734872474 37798429088227930 48624804419273994)))))) (.seq (.seq (.seq (.seq (.w4 113686433732566110 31744294692786125 265927910222397694 58761343871686318) (.w4 181204470685304450 48624804383228026 107318062413978718 326025227345534622)) (.seq (.w4 182892538853136598 341223695130105246 204319804417315914 30192742053384217) (.w4 150519768394564438 109149720049292974 223712187241139398 327819030097761490))) (.seq (.seq (.w4 233140757071463254 246368736730091278 121249480314395018 219207762871392490) (.w4 182190333232617694 108582655305651266 162346690794292870 326022564544189470)) (.seq (.w4 187679163783250042 314766116579642538 339955726112722618 255510394020365662) (.w4 146016800194467503 100699221510393958 330526395896765366 27936397955371238)))) (.seq (.seq (.seq (.w4 217936547069625098 140395233183866494 22594609859330902 182471726541640850) (.w4 58618957170939006 196541708577213054 136733296956477958 194715896631731250)) (.seq (.w4 341224004261451178 138557567002018250 48350051162330486 50881401964531958) (.w4 33576265511534594 326554561771671822 257343142602408278 137577545757559594))) (.seq (.seq (.w4 302378211237888858 275357476832352242 66081900955370426 196541691396820622) (.w4 136733296956477958 341222333653918770 71844107715634 141655763338593638)) (.seq (.w4 157279926534087410 275391548649838254 79869669378951789 314203093648871258) (.seq (.w4 22594609859334038 91416147755339946 151372937771556498 189508927388324214) (.w4 132654688674453166 204319649613811414 0 0))))))))
def a4 : List (Nat × Nat) := [(2042,626465670036362004110578532387),(1815,7583825955),(2008,10344662800240711524908825700851895),(807,1139533864785289251),(1451,123945813638683463328595136533241870128573055830589221320873818320108756688904)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 94507012339209901 162346690794817174 326022564544189470 339957366866122166) (.w4 50878077396910538 255513138549686274 18196555694541994 140389362068423298)) (.seq (.w4 193450307147992922 131102538997765490 162346690794292870 326022564544189470) (.w4 48624804391757282 193482330408819806 145175106572985709 70021120348717310))) (.seq (.seq (.w4 118153276976598950 72554309439004318 115059745168756522 219206835336974206) (.w4 204286368012507358 118575334873959454 58618957149965446 223707767662384594)) (.seq (.w4 182893943436414766 341228415299163550 48624804396728594 114073461825543262) (.w4 96478345555315870 69597164127722774 111538357392579170 135886441044447470)))) (.seq (.seq (.seq (.w4 137993938433802982 244682412122247082 182188980172296414 128286071139406918) (.w4 94508034540766838 24142417100342934 187540500791885826 252137637912974550)) (.seq (.w4 58337473581881006 326022564544189906 339955635981324806 239747022363462203) (.w4 242568609712639030 41314843180864782 33566769321148434 97611054011450962))) (.seq (.seq (.w4 92116669842269498 131102538998158482 111114035965136170 162346690794555022) (.w4 194579527070324950 71522260689498 114073457593877862 181205750598667422)) (.seq (.w4 142886547499192166 136589089189069462 139547007398648694 29625260664626822) (.seq (.w4 185285578522952498 58761520068236358 58900440718968450 136733296938915282) (.w4 37797458290222130 210619374412955650 56938688662410270 240315602038135902)))))) (.seq (.seq (.seq (.seq (.w4 335316671926835882 131099781580525486 162346690794292870 341227989936576726) (.w4 204286891872160938 92158245123331102 121812863890293253 194575146246016918)) (.seq (.w4 48624804391757246 207771120824687710 223706410421915222 12596036466615346) (.w4 144052436593475926 194148509923475638 59323735581328314 37788052300826258))) (.seq (.seq (.w4 58479692969086818 136733296970761850 138702324695770162 152489560687839454) (.w4 255510385635561666 302384498983900570 182470446790288830 48624804391752762)) (.seq (.w4 93945067494873771 59323735540826890 58479692969084562 136733296970761850) (.w4 138702324695770162 240354820413526254 240310406026167701 79875854146014050)))) (.seq (.seq (.seq (.w4 195279220346258770 37788507528172978 156158012375371618 48350051161933222) (.w4 194577375209652226 12324487262741950 153197255187170234 109994196259906638)) (.seq (.w4 149678680543533322 137571584231277198 314766116618574506 141656360224624982) (.w4 66078868791298618 162346690794292870 326022564544189470 48344480765384090))) (.seq (.seq (.w4 113653319405338626 36530605117642414 228351340176672146 149678955590913414) (.w4 184582870330442578 196541691396820622 136733296956477958 195278846584235058)) (.seq (.w4 341222333653915058 48624804421633406 204283932640091230 121817896709888750) (.seq (.w4 23015147184394366 162346690760737390 255518859528181974 113649003092710610) (.w4 194576546378354262 138702324734826338 141661113676441022 58761902289789330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223707192168613506 341222333640937262 113649002963206146 153196988933805922) (.w4 339957341104839002 91552602261655126 152493279922817890 45960223890411714)) (.seq (.w4 132646545356694258 330532215704063702 31737259389948126 153196696988360738) (.w4 252138612893489498 185284371796137826 59181924270150782 196541682806623202))) (.seq (.seq (.w4 136733296956477958 182892598989235250 339957366866253226 48343819341598622) (.w4 48624804421633406 8515744446782558 99013455205705078 133633743589019254)) (.seq (.w4 341219829426097806 255513138539594414 145462461622718774 195133985876813042) (.w4 71844247441310 300832319450318182 196541674216426458 136733296956477958)))) (.seq (.seq (.seq (.w4 49476329014502450 223951551245259850 99012806876007574 332778230094439526) (.w4 182471713532350358 195134316513267342 18798867974657458 255510394020365662)) (.seq (.w4 58055990014976358 155027873344984530 182757410730746458 232719811670249318) (.w4 136733297091347838 140393399319430479 138283264602477886 141654019640074994))) (.seq (.seq (.w4 182471713615709518 341219829426097806 255510394020364822 58055990014976358) (.w4 155027873344984530 182757410730746458 232719811670249318 136733297091347838)) (.seq (.w4 99294621151823183 140668577891819922 300827865270789602 196541674216426458) (.seq (.w4 320539897017340422 339957341043758154 223712187078613462 114640958945464110) (.w4 22592930376260538 58761902463714638 232717234826446466 58055990014976358)))))) (.seq (.seq (.seq (.seq (.w4 223707767662384594 138706576865824558 182749138454779290 241542173921583706) (.w4 211293234987330 37366084794515710 12033276579225214 147291803898151862)) (.seq (.w4 336583996349681702 250869175189048366 21885381805674458 137571614295392918) (.w4 182471692183082130 58618957110380934 223707767662384594 1202211041906478))) (.seq (.seq (.w4 48624804409442578 320536731695648610 309416099236876134 339956980181831934) (.w4 253263154410128766 284508548698543422 329259677185024846 185144729616720274)) (.seq (.w4 106751173826121358 59324504265524854 58900440718968466 223707767662384594) (.w4 341222333640937262 48624804419273994 198801144931883478 182749138608920086)))) (.seq (.seq (.seq (.w4 23583903974231910 317579981718462867 141654019637059478 119699022754811534) (.w4 59042767296857750 106758565626840714 162346690793768566 326022564544189470)) (.seq (.w4 155028281344861078 30048010092880474 339956980181831934 18792644673996158) (.w4 23579089179967490 254076400173130130 131105652975146302 58198209222215302))) (.seq (.seq (.w4 59181924293609074 196541699987016790 136733296956477958 284546391705068594) (.w4 147286220590619101 12602737804384994 200348058996509846 143909921038076974)) (.seq (.w4 136585928133648406 314760417237206058 118575334770548630 341219829426096258) (.seq (.w4 232713665426030714 58055990014976358 223707767662384594 138706576865824558) (.w4 135469275171984794 265004134 0 0))))))))
def a5 : List (Nat × Nat) := [(1707,4178646852090579482825273786155043),(351,139101979156515),(339,139100771196963),(167,139095804616739),(2148,139095804575779),(2339,139096878882851),(2021,1739039985730070773383263994906956755207871193786228622164094466949155)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 30048010092879765 339956980181831934 18792644673996158 23579089179967490) (.w4 284546065328316818 147282166279634973 137993302887439286 152352933237033182)) (.seq (.w4 320114141066761614 132649826779341554 135469880882958038 301398559078163558) (.w4 198933898074194590 232719218927932946 182471692182685054 59181924270149150))) (.seq (.seq (.w4 223707767662384594 138702732870094638 1206643432690762 48344480466272714) (.w4 138557541197088166 23292158521875550 230043188003671822 220334577647554346)) (.seq (.w4 196541691396820918 136733296956477958 140673074765440050 48624804419272826) (.w4 109146726378442594 115058473890417810 156298423450279102 341228415192204670)))) (.seq (.seq (.seq (.w4 143343011074185335 135469837973783430 313497039823902902 309561165985419022) (.w4 182471803851839606 58761227941647494 181204470685304450 18788585873937834)) (.seq (.w4 48624804419273994 309416154991893598 157424830191966294 155588568416721110) (.w4 41165730420167754 156296881540898438 339961816316581274 10630191205553298))) (.seq (.seq (.w4 135609999700725598 278739656041762590 268606943563681578 11471589344085586) (.w4 107320725127757834 109145377724895102 156293767734435006 255510419936710982)) (.seq (.w4 109004627320055266 196541691396820654 136733296956477958 309416945345438770) (.seq (.w4 120967673679029694 11473990108778594 70021055837969214 131804882014897294) (.w4 274939103895559922 139544675126025762 268604332170743594 135606701283678782)))))) (.seq (.seq (.seq (.seq (.w4 118573105667576978 58761936626584710 181204470685304450 138706744193259734) (.w4 115485522660368986 109147649733108466 132230642199337535 162346690794292870)) (.seq (.w4 326022564544189470 317719614327072226 223707767662384594 339956980440960814) (.w4 270855984973587938 317720607402695230 109010790533110854 162346690794292870))) (.seq (.seq (.w4 326022564544189470 154319302513822931 2608009442041882 182330984608105006) (.w4 274931939780526670 223712187241140094 185291278040634578 278280413639676106)) (.seq (.w4 140533595553334218 251152587287105738 196541691396819994 339960845776654854) (.w4 115056176039667170 223712187211127006 153446261278053586 77624595499259970)))) (.seq (.seq (.seq (.w4 58761343974577222 181204470685304450 341227989936576726 274931935485428546) (.w4 77657563841105790 341228415244373985 154325375598763171 196547773088995722)) (.seq (.w4 136596145765814790 41165730395652230 326025227345534598 339955575857682646) (.w4 31183744510563474 267481614773456946 149964618134265942 157135774560623778))) (.seq (.seq (.w4 108580911556269198 309417366125610630 107456403424224702 223987168125849386) (.w4 236374755769783506 162347519846981074 115479282059908126 15973823172216991)) (.seq (.w4 245520746826501898 77620416592681810 16543868405618266 274931939780526214) (.seq (.w4 223987881113226386 185286755412811218 125048572140786746 58198209222215302) (.w4 58337473581876850 223707767662384594 182753596790083374 198802076977403306))))))) (.seq (.seq (.seq (.seq (.seq (.w4 268636011820027090 150100665350294529 58761215188992106 223707192168613506) (.w4 182753596790083374 341222831870121386 181486521173481498 137571382484830367)) (.seq (.w4 182330976115301186 196541691396820450 136733296956477958 339957366866519090) (.w4 15946396770308462 151369677887832698 258045898038515734 77616864414728658))) (.seq (.seq (.w4 182188284366232382 118573105667576894 196541691396820450 326022564544188934) (.w4 309417331893407590 156995999182169534 201188377932146146 181346878920398414)) (.seq (.w4 4826769241871390 137571404049219602 213293425416936614 125050796932929562) (.w4 162346690794292870 326022564544189470 341222831655167422 213328992051597098)))) (.seq (.seq (.seq (.w4 150096533513640245 32018815948751058 151367676483798594 77477952487624758) (.w4 213290062558600290 135606709873219162 58761228009542690 181204470685304450)) (.seq (.w4 339961352541378774 341222831661061650 128007339706388266 37789156241117010) (.w4 32018824432254978 215262444602459714 181342652701935794 58055990035026982))) (.seq (.seq (.w4 223707767662384594 193172577564823342 193342632323519862 56366409940542893) (.w4 235387905375541222 38219524801234362 493777395582118 77616855828856834)) (.seq (.w4 136732124441679898 326025218794656802 189513402732712454 150102271730585386) (.seq (.w4 147714407323340162 37930378774484343 31877726475846150 182471713540342734) (.w4 40743814536136863 18789040958537746 146016129864499714 185283272238106794)))))) (.seq (.seq (.seq (.seq (.w4 339957345379488826 338231276376231722 492664996698422 181481564630089730) (.w4 86739801543218586 151365644973836630 21188665017312270 153625291510714182)) (.seq (.w4 146016864332752330 143202793357645798 117309204292374070 181347768000253830) (.w4 58200520029049914 109003866999817842 196541691396820450 136733296956477958))) (.seq (.seq (.w4 339955635993781298 213291831969909970 150102271730847638 117350294210678146) (.w4 34270225124622905 77482556629648962 122657340541044922 121672139375054746)) (.seq (.w4 182471692181901102 162350642317956158 341222831661061150 20059380855770375) (.seq (.w4 70383795634646 21187921962402878 326024961097405506 136733296956740642) (.w4 193342744034218502 219764188747732969 61715379663603978 193307520922887322))))) (.seq (.seq (.seq (.w4 147705714195235726 77482861635244086 181344396315007450 85781270880785446) (.w4 84235202960230230 162346690794292870 326022564544189470 115485483859251046)) (.seq (.w4 136596145743268894 20448630389544878 1759349818589186 339956022637429354) (.w4 181486521173481498 353004713643814 258043157724865966 298299890584195242))) (.seq (.seq (.w4 58618957165298638 136733296938915282 217097989082522674 56370902615397410) (.w4 16397478618243359 122657301924616318 58618957165303982 223707767662384594)) (.seq (.w4 157003043057504046 140534256078661090 493206142386746 220466428742926338) (.seq (.w4 222299482114819018 115622265648513934 182467874064896102 58618957159273534) (.w4 298335117942920658 0 0 0))))))))
def a6 : List (Nat × Nat) := [(2424,925731),(1809,1148551510743441443),(2257,1148541613930807331),(820,1153045213557538851),(1679,581899828179357425053247463459),(1908,77380550672819038178615331),(551,3488888926380982451944551711236113),(833,5192898569031077102701878816251939),(1373,23386736059097186357880456960455797142132602724384),(1515,42540225070074943389621509614684053539),(2119,862818269603225214756226811928677301949500575996546021337519249039364)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 309421317568274717 217090906642785726 298333829470295074 276065880121874977) (.w4 52144439917085866 19633509155799046 1760299074785178 151371464591480854)) (.seq (.w4 298297820511668394 136589312502732826 182471692181902482 58618957165302846) (.w4 223707767662384594 309416949762821934 189506358925141438 235351846148968814))) (.seq (.seq (.w4 42018565136129674 52147695500854410 20628446708695046 140532517501865238) (.w4 216946892019802650 182471808118103598 58761717577225278 223707192168613506)) (.seq (.w4 309416949762821934 189506358925141438 181346879050682734 271873871694730270) (.w4 634562100142193 18085340649684994 136304620426952730 194715883734373522)))) (.seq (.seq (.seq (.w4 329400890320070078 101827234336542966 274656400712597510 231022165568324466) (.w4 292245850872287502 150100128496293462 140391406567231590 231867741737919002)) (.seq (.w4 185285132068261278 118574016316380230 58618957127290338 196541708577212662) (.w4 326022564544188934 115481180448432730 341222831730002974 181486521173481498))) (.seq (.seq (.w4 150098900142956079 140391406446385134 196541691396820266 109145446556836442) (.w4 215264613744316782 181486525603192366 181204470629603542 146018672680146927)) (.seq (.w4 298293490981081190 217095871717906414 58761520067318818 181204470685304450) (.seq (.w4 309421317568272598 65345675873691070 188947652490102694 115622532023256830) (.w4 72413056330305638 196541691396819074 136733296956477958 189506358946767922)))))) (.seq (.seq (.seq (.seq (.w4 219103459707522834 150106605364255365 225254969381819766 58618957165299542) (.w4 135751720813139410 181486525603190758 181204470629603542 37930378774485251)) (.seq (.w4 151363815330218502 189084528883994794 219058268054556566 146021713350952514) (.w4 271838601471140010 219203442180558086 182190212842986962 58759918045434918))) (.seq (.seq (.w4 181204470685304450 309421317568272598 268636205236692414 18226662285312537) (.w4 182471713507580214 65234302203759879 150802952718454218 58199235843919110)) (.seq (.w4 125047940672325234 122234741381465734 155169860656893714 223708235879359970) (.w4 181204470805892910 124246392509370646 137575423936111893 34273368838970178)))) (.seq (.seq (.seq (.w4 153900835150300738 77900590093244462 125047159133636794 162346690794292870) (.w4 326022564544189470 109571236520596918 339956980281838994 328804737976968674)) (.seq (.w4 46380078515029570 245095910077960382 40744926664793734 16114942780440586) (.w4 124349063660511606 125050900015682706 162346690794292870 326022564544189470))) (.seq (.seq (.w4 109567658875622810 182751986191503674 78043632982009278 149542499949416486) (.w4 142785258025848178 211320867218331818 109567865129209642 155169126358523762)) (.seq (.w4 58761520148451654 58055990014969474 223707767662384594 182751861623295790) (.seq (.w4 115485522660368986 90706352917880275 16537288670118458 274935285597929486) (.w4 139545418165718430 270153861779759002 191338458900926778 185284427690611926))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58761717636600898 181204470685304450 182757578048477398 240559077383546302) (.w4 145456585849110870 142787452860827294 21748505491873598 314337792294191718)) (.seq (.w4 122656502960817098 85785063451725722 58197453307971206 59181924257302130) (.w4 141657811951228370 3032545728991546 38070746878509646 352739425063166))) (.seq (.seq (.w4 270149867614176398 223709339596563506 182753197224563858 3167728695223742) (.w4 293509004980192202 90850612276563930 137580092623620582 20759941583149006)) (.seq (.w4 492591962063390 139549609961260174 182190333204569598 58618957165302850) (.w4 223707767662384594 232713760183750446 182752325493920058 633466051863998)))) (.seq (.seq (.seq (.w4 227084376345745534 115622549107574930 162346690793768566 326022564544189470) (.w4 317724485944676198 281450167002272022 220184953782338117 281409102651401646)) (.seq (.w4 150804576046744522 90004344749625498 317724485974298938 214459122545135894) (.w4 149538020305213129 31878018344749642 74249219246853978 195557581245187718))) (.seq (.seq (.w4 58055990014976358 223707767662384594 153900676510453550 353005647762714) (.w4 151789579802444242 250553715388257354 142784884235112234 222016916255215770)) (.seq (.w4 34133335749895438 91555536657384398 339676596224200958 25404003563147482) (.seq (.w4 70379527536718 27796145739209634 137577438388232566 181486564123939874) (.w4 58761717548651586 195279233131284098 155170182928340402 153906139698374114)))))) (.seq (.seq (.seq (.seq (.w4 138702840110846274 58055990014977470 223707767662384594 297701517003657006) (.w4 33570385798563594 58618957130695630 223707767662384594 155166811394477870)) (.seq (.w4 339956980277781986 25967245617963279 182611540655678346 152393890180437054) (.w4 324296899167199529 54818576848979722 55662937260629638 29625247741838642))) (.seq (.seq (.w4 30335596725476990 150809304853582078 182471803852231826 58618957130699910) (.w4 223707767662384594 314765330802609966 339956980281838994 136586867671279074)) (.seq (.w4 115620204132762218 196541674216429734 136733296956477958 34138283540948018) (.seq (.w4 182752325472035570 274093629844334014 339957345378441910 314062570904133231) (.w4 136586116859895722 235383683485474414 37229560619146890 41307739458707078))))) (.seq (.seq (.seq (.w4 5700214058583138 29625247741706258 218496529327915846 182612545608024926) (.w4 58760111210566722 155172523567679106 138702840116880866 196541674216426458)) (.seq (.w4 136733296956477958 34133490356659250 182752325472035570 224973265808893374) (.w4 12596381283061722 66078022511038250 162346690794292870 326022564544189470))) (.seq (.seq (.w4 182752364119002982 220861008744359358 326585905272654130 58618957128735030) (.w4 223707767662384594 153897485349752622 1030314652537930 220192757687848714)) (.seq (.w4 182190208585630298 339956980307268646 303228107877026099 235387888200126270) (.seq (.w4 304634684019901882 41869443605528710 493777376707718 37929919195447302) (.w4 219251762 0 0 0))))))))
def a7 : List (Nat × Nat) := [(2076,425889156430733172875037220881),(833,261365438793653014311926907780855700414496),(820,1153060058173136931),(1919,42706195963483302688933599915463876643),(1999,20828907448949528470204644113802084278681418883089),(1523,2765616391318667940044195983058183154756984867),(1082,7527091307032787558435),(591,8722032888608910914648646192799790),(2115,2832514540036207276763788294998071384132141091),(1087,20828907448949528470204652275564305979133246431267),(2026,37887561937076549784519866914355552287),(2320,1961770909942259942035915386879925167411557902769564442656),(1672,53218458593578804008853186830176133974836537967569885677162502962184977911997351065813023)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58760519343479329 181204470685304450 182757578048477398 232751723412657230) (.w4 138277376273490901 232716560502952154 106755430260219818 152357417290499018)) (.seq (.w4 246933619351429874 162346690793768566 326022564544189470 182752363944677222) (.w4 191338686673135038 333199016740033795 151786358384435006 21746297987469350))) (.seq (.seq (.w4 222016916329142370 34133511879331930 58055990145523982 223707767662384594) (.w4 309415601143090990 155166811290539542 155449205368759778 314769767370395926)) (.seq (.w4 63406839765115718 115620204157542206 109002956459415718 162346690794292870) (.w4 326022564544189470 222058946916323174 63127285509982629 58618957130698942)))) (.seq (.seq (.seq (.w4 223707767662384594 182752364134469422 334011767538656702 117313400433607446) (.w4 77621082271318618 31883816560559054 192323642728190106 214418213088726934)) (.seq (.w4 155452800256380306 134760244939657494 155590028874157122 341228415181198774) (.w4 149925358738149306 110454157248105838 58767940933849057 181204470685304450))) (.seq (.seq (.w4 309421317568272598 115479432397923774 155588748785159198 274371888938127683) (.w4 12037206549273066 146867650200535950 63829005921882134 118580158140062854)) (.seq (.w4 58055990019689606 38073719165751142 5419645284974874 139549609960865794) (.seq (.w4 109004696096281746 223987168121523202 108582303187932490 162346690794292870) (.w4 326022564544189470 149297665436617710 149261214156656593 110411860441894634)))))) (.seq (.seq (.seq (.seq (.w4 220184416879975386 46514360656009282 182614405312619238 184864259552252966) (.w4 109004498410869822 162346690794292870 341223617713738782 138559388140507066)) (.seq (.w4 1621936524430318 41165730420163150 274931935485428546 326024243876663166) (.w4 136731218198206678 20235208159208894 122238701506864261 58763555900296610))) (.seq (.seq (.w4 181204470685304450 141662695494459994 113226820619275474 223712187211127006) (.w4 122833391175800018 327993306053939177 246080918002145394 137430773853135590)) (.seq (.w4 182331057773810830 341223617713736718 47077323366927506 139549609961259022) (.w4 246224374251201982 223987223982312866 107456403281089866 58618957150359878)))) (.seq (.seq (.seq (.w4 223707767662384594 143306565222993710 162346690880936330 326022564544189470) (.w4 136163800371663174 240597859755695734 31877408364105318 145038097231974582)) (.seq (.w4 230041663396060434 58761227941645446 181204470685304450 107457300929385550) (.w4 5418696132332690 182613559115710466 41024988620330050 191761663454551686))) (.seq (.seq (.w4 136732193189471282 142327024785630654 218501189244360778 135469438541828310) (.w4 120971381115784938 108584540863665222 113226833534456906 29345022600478854)) (.seq (.w4 139549609961127946 246224374251201982 223987223982312866 107456403281089866) (.seq (.w4 58618957150359878 223707767662384594 151680444706393902 135467479834106037) (.w4 143066771663946086 151649258859472378 122800972761596478 274931939780526214))))))) (.seq (.seq (.seq (.seq (.seq (.w4 107459907929705670 109004498471032138 162346690794292870 326022564544189470) (.w4 187543116698293322 191794240796429342 58761227899574509 181204470685304450)) (.seq (.w4 194579527070324950 77621304546010558 341222831684259202 152214583858595999) (.w4 37794773971830206 58760519342822542 181204470685304450 182757578048477398))) (.seq (.seq (.w4 157419109438531006 135600794556797098 122797034150370134 919374339578730) (.w4 139685442694611854 34269962886384642 58055990124679270 58618957150358542)) (.seq (.w4 138702324695766482 141658353282520138 254674091019930654 122656245247447414) (.w4 326024243872207214 136733296932623574 222685639509091810 41877793052361906)))) (.seq (.seq (.seq (.w4 41914961823859846 152217981248016653 37789400967742722 184582866046484482) (.w4 196541691396819334 136733296956477958 341228415181202482 150097577331986274)) (.seq (.w4 153614970999183547 146025471636209698 58618957128734906 223707767662384594) (.w4 182893943436414766 34273712637154718 341222831693302234 295480867353434299))) (.seq (.seq (.w4 246930720233947998 58055990055340506 196541691396819334 136733296956477958) (.w4 157003042883052594 54788865327965666 274939078058902970 71612180661798)) (.seq (.w4 222718048448480306 185145820287795558 339956984613508230 222756879224874466) (.seq (.w4 152770550099682185 153622890638286462 323768947817126530 185281876230737974) (.w4 58900440785425478 58618957120212266 196541674216426602 136733296956477958)))))) (.seq (.seq (.seq (.seq (.w4 187543077856158770 135467604578470942 211884696244326 30329953346066774) (.w4 218223373590139126 919374339578730 188101775870201958 122797695762371806)) (.seq (.w4 182330984759497874 58760583649494646 181204470685304450 141658353282518886) (.w4 254674091019930654 122656245247447414 191761517441913038 223706986001933362))) (.seq (.seq (.w4 25512418514898734 33574272813957126 324334230013936478 185283611626641466) (.w4 58200515735000134 58618957130696306 223707767662384594 339955636116197166)) (.seq (.w4 341222831667746326 233103125650016010 633402453983298 293508605361061890) (.seq (.w4 188102312673477246 181344761373071598 194575146245362746 314762723628623294) (.w4 156997287611931718 18895943894640098 339397410358494698 182188868446257790))))) (.seq (.seq (.seq (.w4 51581961507411010 55388592142615846 185145820293825838 339956984613508230) (.w4 340339847773890018 215121939043916174 152777533742713474 233414501272457446)) (.seq (.w4 71521985168806 150099239537804582 34269962886387950 184582866121852682) (.w4 93099637455653254 162346690793768566 339956980266505246 138559388164888086))) (.seq (.seq (.w4 314764196807906674 115479208888310854 219203429290413470 155591021019338058) (.w4 122839056237664470 77908226620201021 150106605401870122 58761717548648278)) (.seq (.w4 58055990027421314 223707767662384594 89583640037101358 151373582020579302) (.seq (.w4 328558716835371407 58760472008132830 181204470685304450 151373118145239254) (.w4 148971479694877819 306029690 0 0))))))))
def a8 : List (Nat × Nat) := [(1105,1135030815048695843),(784,1067482318060748835),(1362,9298217482770996273187),(297,1272668251528575905246247903261),(329,10425787481752724767625882825416735),(872,76170628602835667385606161),(1635,212282292039317053037220533137750284657552657196564727548560564240),(2334,1814656576314800182983968164747206319346429482841344860168)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 152777568156591225 70860565324682 63125271127459110 122797828802682002) (.w4 182330976140463518 196541691396818774 195419970607190534 109146245289420222)) (.seq (.w4 157281915273548154 115485522489970410 187683390192162902 151402525867315526) (.w4 195559286318507285 135459863991657918 18938488913855654 70375223132198))) (.seq (.seq (.w4 182190208481559606 339956980307268646 61581800510820158 12033431200010246) (.w4 58759917876746550 181204470685304450 138566006704904406 209920377176397066)) (.seq (.w4 216947484722013630 257343004147683134 216957032600111638 66080440553112154) (.w4 162346690794292870 326022564544189470 341222831655167422 216989794708292554)))) (.seq (.seq (.seq (.w4 210899337716240437 58055990002254890 223707767662384594 193166431466622766) (.w4 92787626422244734 153619630818790018 93098624100541878 162346690793768566)) (.seq (.w4 326022564544189470 193172577442534478 193624244685706622 143204798947992665) (.w4 37512976782393526 193584417415436958 334045073702324426 66078022511041906))) (.seq (.seq (.w4 162346690794292870 326022564544189470 138561784941317990 341222831666827638) (.w4 24278722441287531 37928755259446654 12315383006168114 257348554261204998)) (.seq (.w4 21751477604386522 58055990111964998 196541691396818774 136733296956477958) (.seq (.w4 198942814412940338 314760434337912022 216951418995678278 210940723966972278) (.w4 334185570661113925 90008248929026838 61861902298581514 32022423743958190)))))) (.seq (.seq (.seq (.seq (.w4 181486525495968642 196541691396819006 136733296956477958 34132171848098866) (.w4 150100244567368434 341222831699990550 114210359539177323 196541691396819982)) (.seq (.w4 136733296956477958 152253152692085810 276338060704684181 334041040824509890) (.w4 182471803854724466 182893943302591614 157278947475793342 150106137057103682))) (.seq (.seq (.w4 148977454113004915 117453527918510698 196541682806624130 309415601008218630) (.w4 140534154051265982 32021560506783322 210901253213065270 151369789558033794)) (.seq (.w4 341222831678624118 157418211580121018 187683390192162902 123958715638026566) (.w4 20063185995898541 123925605728977514 200766672281994126 150100244526600090)))) (.seq (.seq (.seq (.w4 151367362793510934 254668585018397046 191761517442306414 182471692181902482) (.w4 58618957149967422 223707767662384594 182893943436414766 115479432397923774)) (.seq (.w4 191794760444220630 341222831679017253 342062828630479143 277051235561181218) (.w4 108580911713165398 162346690794292870 219204593267708958 41165730380715222))) (.seq (.seq (.w4 326025227345534598 339955575857682646 267163393113658514 152919740065055714) (.w4 185145820459640314 246083632553332886 182750942302112746 58761228074427838)) (.seq (.w4 181204470685304450 223987224028059734 136732193189471282 152954619607948999) (.seq (.w4 167553097415856781 168679018878669482 169945690634785474 171071629197513446) (.w4 171634592037147402 97182197179552470 152915239119424862 166427167524459158))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165301233256829554 164175298989199954 32304233744503346 63684793800397334) (.w4 150668971273815766 137578598007119558 172341509273362582 154605381848993546)) (.seq (.w4 133211763136601058 182612451101707630 163331419536430222 162486397691040806) (.w4 58200485651748226 63546659031942770 58761717568310286 181204470685304450))) (.seq (.seq (.w4 341227483173295542 19073385080494166 173182755949319562 174590169488757574) (.w4 176138329106617194 177545746941154198 178953169070789566 180219845122003942)) (.seq (.w4 198937883829278334 184582943482647686 175013009042248570 195135858514138190) (.w4 493786231280446 185285162135913618 154466229010376126 223712187140085066)))) (.seq (.seq (.seq (.w4 202631547073270994 80015298797968673 309700103823624466 182188877026103430) (.w4 58618957147608126 58198363862796494 59181924257302130 223707767662384594)) (.seq (.w4 339955636116197166 21079633044645346 233698888065162069 109006749031268922) (.w4 162346690794292870 326022564544189470 21044619408281410 198942853077074526))) (.seq (.seq (.w4 143063941415207511 21044869665727146 58900440910860338 107318062413981154) (.w4 274931939780526670 198798052583608190 118014343307134582 339960845715049502)) (.seq (.w4 118577057191890066 162346690794292870 326022564544189470 267194804424511294) (.seq (.w4 326025227533358874 267229478750066902 145878772645306481 151232110160847530) (.w4 59040443697402122 181204470685304458 187680130318542306 223987168125848554)))))) (.seq (.seq (.seq (.seq (.w4 136732193189471282 31037299065851710 341227719420091818 147573695717745463) (.w4 341228415299161902 1765972669796451 145874769608511246 289154058387001314)) (.seq (.w4 317155299550238902 78891555063140450 157138115304689394 41165730380715646) (.w4 139544494724030086 191759541819349078 155591016595524638 109004498471029970))) (.seq (.seq (.w4 58198617244108422 181204470685304434 195564689488812246 341228415192732746) (.w4 235805668200975571 138275662495030910 318986123968975106 192602987581480090)) (.seq (.w4 333626451922063258 149677074320138778 182330984759497874 58618957165300102) (.seq (.w4 309418195150902738 109849842520364898 310682367209181026 136736883230581810) (.w4 339957341084782898 207943807543708167 274939078018928510 211125597962378))))) (.seq (.seq (.seq (.w4 1769554462442066 185285097488319070 116886102643377790 162346690794292870) (.w4 195558972968342558 142923032037758030 341222797497410174 194575154810523438)) (.seq (.w4 141515708596168126 293796273841406539 58618957165300206 196541708577213770) (.w4 136733296956477958 20940429049537586 21322359016202993 109849722111987906))) (.seq (.seq (.w4 142923152283866978 341222797497410174 194575154810523438 20908010402686398) (.w4 309415540838960886 109849842520364898 194574304580538702 153161685524223050)) (.seq (.w4 335880188718948722 185145738824065778 58761936679932994 58900440718968450) (.seq (.w4 58479692969088866 136733296970761850 138702324695770162 194574334497722674) (.w4 310486462 0 0 0))))))))
def a9 : List (Nat × Nat) := [(9,6511193263017321306867350840270864),(1057,6125837408552027658642570749534243),(1048,599235522865268121798059515934),(820,138553566289955),(957,1013423178809057315),(2368,42539799070128674239746239708533219363)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 245491538085356801 301815832442244482 4715210537244798 38210230236414534) (.w4 56366405821203506 182470760025367810 58618957165302846 223707767662384594)) (.seq (.w4 182752355544534830 341228415192207694 91559590214337422 153196980317130578) (.w4 239756149070303454 29485670198745154 182615981439779014 59181924270150722))) (.seq (.seq (.w4 58337473581882366 326022564544189906 32022011459867142 154038901273464798) (.w4 191870366042232218 327148490286110878 333340935515742962 136588096900370398)) (.seq (.w4 118577753000972330 58618957171985890 309413174238186826 58337473581882366) (.w4 341222797296080086 147430123417309466 196541699987016790 326022564544188934)))) (.seq (.seq (.seq (.w4 182753566565930194 339955635981326178 332075848405263619 120685014219693998) (.w4 210621887044586298 125048971626355006 326024389751539334 182752355386068018)) (.seq (.w4 162344865507780066 32021938485007390 115479878882234650 144013602752239002) (.w4 340239331362801594 102815712499146942 85783658858221166 58197092538583490))) (.seq (.seq (.w4 134760846116587122 134337997953634398 122375440306087170 237643484764644626) (.w4 253681103078886370 125048971626355006 155870120630093446 341223617713738034)) (.seq (.w4 339955635920115554 196541699987016790 136733296956477958 77203459934757938) (.seq (.w4 199638788099869870 148552986770086562 125048876934955646 58479692788860550) (.w4 181204470685304442 138706744193259734 341222797296083546 134760846112133426)))))) (.seq (.seq (.seq (.seq (.w4 194573101809209690 218884640698738110 62846600789825854 87191235647576354) (.w4 125047468225924934 111114035965134978 162346690794555022 210623600742832342)) (.seq (.w4 109851332834432030 182752355558691150 339957341022130270 239612512648464815) (.w4 142921284015163130 76635378555357014 59042767296333446 223707192168613514))) (.seq (.seq (.w4 181205943979675438 155870120750157670 147428096211494370 148520144432207258) (.w4 138416168277313758 239747438984237314 29485670210410562 13308782948319966)) (.seq (.w4 137435725974146834 339957341058040718 142921653382324499 141656394596426002) (.w4 134338698025444082 194579990944621826 140392964609910206 19079140246489574)))) (.seq (.seq (.seq (.w4 41166688154485206 139551667468308638 77203461113189646 137432818388634798) (.w4 118576902534141074 107032648802831842 59042767296071294 223707192168613514)) (.seq (.w4 210623094112980782 109851332834432030 182752355558691150 147427288738894106) (.w4 87232433082928338 153197409767464425 29345319156261770 41026221248937986))) (.seq (.seq (.w4 189648024085143174 185284388857651342 76635181089363014 58198363841037958) (.w4 154040533515044466 111116746266840822 162346690794555022 187542652652558550)) (.seq (.w4 181205943846244658 156152308809928550 341222797504220906 269415828772820378) (.seq (.w4 153197409738885990 29345319156261770 41026221248937986 185285161985318534) (.w4 76635181089363014 58198363841037958 134760846044235378 59042767379045290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 223707192168613514 154887329282592558 138702324740723786 134338698025444082) (.w4 194579990944621826 141237728863167934 149681077127811330 29350485816711234)) (.seq (.w4 492591946728014 182608147457180806 182331049183876238 150941997922585958) (.w4 333340806649285038 134760846077526926 297877699606026002 253682924265607042))) (.seq (.seq (.w4 155870120721064842 111116746266846690 210619374422525582 58761520186462054) (.w4 181204470685304450 154891555354122454 339956980318538962 144047592037585135)) (.seq (.w4 227080583866032514 185140657740388502 150945279207216254 134760846077526926) (.w4 87195964542098378 118014150109628174 249179075653213226 58900440718970974)))) (.seq (.seq (.seq (.w4 309415601035613394 196541691396820266 136733296956477958 51585866641515570) (.w4 314765047173160582 155871538225155786 341228415192206546 85219562261352687)) (.seq (.w4 144047304282154438 219909702466476194 233699167242620742 70993866981934) (.w4 250307389159969006 118014231696576270 320115159136278722 66078868735202370))) (.seq (.seq (.w4 58761717525974314 58055990027421314 187682883388773454 111116746266840114) (.w4 162346690794555022 187542652652558550 181205943846244658 34132940604378982)) (.seq (.w4 133217638503878850 32028191894217986 134760846219350058 339957341022130522) (.seq (.w4 339679366342026123 633488372465866 27937544672968706 77339611524700282) (.w4 32027547631159450 87191480665968682 133212132567748950 195559239358418874)))))) (.seq (.seq (.seq (.seq (.w4 154047594298283438 339957341060140790 21754276853288146 330242893818171358) (.w4 51581567541252138 46663774102556542 185282099587253382 56375777404851342)) (.seq (.w4 194573690225886158 1766697259738558 339957341047685738 121671658507765179) (.w4 240595269820813654 145593909035997494 51582679704080382 196541691396820450))) (.seq (.seq (.w4 136733296956477958 341222797296084018 56369532522271026 194573690225886158) (.w4 71521946903998 293795362267432238 240595501734762654 77902595839296398)) (.seq (.w4 58761717550221490 59181924293609090 136733296938915282 138702324740727858) (.w4 341222797296080086 134760846112133426 78359765224199578 228632815316832477)))) (.seq (.seq (.seq (.w4 82552606585196142 149678517309742582 244115906136838270 58761717546681230) (.w4 223707192168613506 181205943979675438 341222797296078694 56369682846126386)) (.seq (.w4 156293093393236942 147426043389482394 148558660450032411 149678517324940038) (.w4 339395769680471266 81981375875582342 59324504265524854 223707192168613522))) (.seq (.seq (.w4 181205943979675438 154042758164189030 234786456652944794 153196469352597214) (.w4 37366775996682398 244113616768405502 227084543886692318 70499755689010)) (.seq (.w4 85781219318891822 162346690794292870 326022564544189470 341222797363974450) (.seq (.w4 194574347337928986 136590231534642622 37789710025917743 31881299888643718) (.w4 339427243305409578 0 0 0))))))))
def a10 : List (Nat × Nat) := [(1047,138553564880926),(366,673501646363912075992623218719),(1734,53174637270798616504624979698419736593),(331,1135030811961057315),(2411,7285871749566563712962687838901465919090045002871361696810951786872818480483072729105)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118576988496537005 109855052201526918 335874240185831706 246652861636087498) (.w4 182753566565930194 196541699987016790 326023921741664774 339955635939907798)) (.seq (.w4 339533144317273519 122090748381438998 207804689160675094 125055615822793902) (.w4 111114035965136558 162346690794555022 210623600742832342 109851332834432030))) (.seq (.seq (.w4 134760846112133426 339957341059747530 55531158273238498 129558068731118026) (.w4 122093969781496642 188805682324512534 58761936626584722 109851551918917250)) (.seq (.w4 155870833852878686 154887329208673762 59042767411942810 210618605751568010) (.w4 136733297091351582 19043291527843686 274931239738738030 225110297801592726)))) (.seq (.seq (.seq (.w4 118156670018722858 339389452009544638 58481995006416018 58618957159270010) (.w4 134760846044242522 246652861636087498 154887329108137826 111122621720237466)) (.seq (.w4 162346690794555022 326022564544189470 41167207862805935 140394034981175814) (.w4 199642997162188958 280000838938336298 142928271855518602 185284968836048302))) (.seq (.seq (.w4 125048877083595834 58479692788860550 58900440718968442 136733296938915282) (.w4 181205943964214322 155870120750157670 154042758164194786 339434012215676662)) (.seq (.w4 301812800101482965 139545418119454342 279720025349890206 58337473654758342) (.seq (.w4 58761717575650602 223707192168613506 210623094112980782 182752355370079262) (.w4 341228415192207694 135460199762664391 182190208755505822 182753197226923046)))))) (.seq (.seq (.seq (.seq (.w4 240555585575134654 148555679735415134 38069522940494454 149674368275776786) (.w4 41031787526684682 202457042612978834 185285162091617926 58761717520860790)) (.seq (.w4 181204470685304450 138706744193259734 154887333591716174 135751682182419866) (.w4 37797973639207231 7396717515318350 58196937983598166 58759840627623538))) (.seq (.seq (.w4 181204470685304450 109855559080417494 194574304580538702 34273742701925450) (.w4 149639361064537874 137573654607101990 114212914955223250 253685664588698874)) (.seq (.w4 58761468469123390 58900440718968450 136733296938915282 181205943964214322) (.w4 56370941245591398 134760846235075534 250164985243307794 341222797320857006)))) (.seq (.seq (.seq (.w4 279828946917201306 145596644787034786 250161858391511198 58618957165299542) (.w4 136733296938915282 138702324740727858 154892019228412978 194573690225890378)) (.seq (.w4 293232343616038334 145594819448087014 30329905985032450 58761519967437706) (.w4 58900440718968450 136733296938915282 181205943964214322 155870120750157670))) (.seq (.seq (.w4 154042758164194786 149719877912694518 150945631461122401 38071064909126302) (.w4 492591951053634 139549609961260174 182471726545310990 58900440718969282)) (.seq (.w4 154887329108137826 286612940912661578 196541691396818702 136451822114639662) (.seq (.w4 142919303993168390 41842966504871322 39240949409063378 37789589956268225) (.w4 145594127852044410 286617674187213998 250165247102619806 147432876658984238))))))) (.seq (.seq (.seq (.seq (.seq (.w4 155870120701006106 118574858104279386 162346690794292870 326022564544189470) (.w4 339960845778097562 137578210377967074 34270555530797350 32057281691584066)) (.seq (.w4 137573662988636289 195419970608239674 493086185689438 189648024274928786) (.w4 156576393732625938 196541699987016790 136733296956477958 309416945308603602))) (.seq (.seq (.w4 90746150258156594 151088937215008477 109008849238953742 195138495516313222) (.w4 191899295651531810 59181924293613078 4725119153804502 274931939780526670)) (.seq (.w4 155732097683099518 59042767387563418 181204470685304458 155028066594658518) (.w4 339961352702202954 292953565866857618 492725272384950 189648024274928786)))) (.seq (.seq (.seq (.w4 156576393732625938 196541699987016790 136733296956477958 309416945308603602) (.w4 3488907477853234 3454315767992481 182471713717030666 156853719680617486)) (.seq (.w4 198938296090823658 187675246810828106 493163495100766 189648024274928786) (.w4 156576393732625938 196541699987016790 136733296956477958 182751152794440914))) (.seq (.seq (.w4 185291278216929882 153340170230464611 196545552550265838 136733296956477958) (.w4 341222814519469106 182752359717081418 237323128762475098 198797489773548830)) (.seq (.w4 111117025388859722 162346690794555022 187536876002546718 309416945271771446) (.seq (.w4 259703095227393470 137432676399124242 41165730398537450 137013599368322694) (.w4 58203431932337002 120404256459261554 120686087961515314 107318139748421010)))))) (.seq (.seq (.seq (.seq (.w4 59042767426884878 341222814548297354 191897354281094158 59181924293613078) (.w4 223707767662384594 156575186876572722 194574330202754862 152595351136576090)) (.seq (.w4 243696266275528934 97886116532129794 40743505073738090 141657936484048518) (.w4 90714388804341198 58761717568572818 198938296090822274 187675246810828106))) (.seq (.seq (.w4 190917672503939422 194574330217698574 58900440718971234 223707767662384594) (.w4 115479840276680494 326028766556787786 98167221092585302 81419126174060770)) (.seq (.w4 224970857397690562 135747554626702238 84234700409476162 50881388868208498) (.w4 139549609960865794 138704330410235026 126178749781053370 297453464139138678)))) (.seq (.seq (.seq (.w4 201188055784163858 107318161106212126 59042767426884878 120969521445537418) (.w4 122232297545207142 198938296295952734 59324504392667466 181204470685304466)) (.seq (.w4 155028071065917654 309414892315677770 3700499926164926 266070361650430002) (.w4 190214225388700326 138698583682780174 4717980954203574 277890330471759886))) (.seq (.seq (.w4 41024988628452238 198797489900297862 187534500732275798 191899257010721938) (.w4 59181924293613078 155025678611322070 156857868709336138 58055990233338206)) (.seq (.w4 223707767662384594 136736844718875698 23893712807467610 175153183868654461) (.seq (.w4 174449517900534682 173745851932939186 173042190260442054 172479257486234586) (.w4 172197804004021230 167744510 0 0))))))))
def a11 : List (Nat × Nat) := [(820,16913276963),(227,49329248722194412066553861656011583499113647562781),(644,123158255771683),(24,1135028055597932575),(1056,1008876139747500063),(1686,9297438262717139124255),(169,76170554455554908743786525),(1279,31937311931291946292192580798758921253915992827)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 171353400535880465 98170585187685390 54118205153153954 209770830609843710) (.w4 170367937461162986 169101261410210530 167834589654094526 166286425741005458)) (.seq (.w4 165160491473375854 164034557205746254 162767881154794030 181345216760975882) (.w4 177267226906399266 195137847089631594 184864135007114106 184582647134491502))) (.seq (.seq (.w4 173319468892882414 41165730413093330 107317989325348486 58900440718972174) (.w4 228773569883475898 111680563703385630 109286389971493126 120965660150009314)) (.seq (.w4 59324504396731726 156434496632850066 182752359710533090 194573101816944146) (.w4 58055990019695194 223707767662384594 195277498086919982 91554393157248446)))) (.seq (.seq (.seq (.w4 95217284213318106 182891207366871782 40743505073733786 198797489900297862) (.w4 187534500732275798 58055990145520786 156714988019191654 109286389971493126)) (.seq (.w4 120965660150009314 194574330217829710 196541708577213770 326025218794394118) (.w4 155026516129944790 309421781443089482 50700846736549310 152068361801893374))) (.seq (.seq (.w4 175852030726439066 139687770543032654 84235069885060238 107317121793988014) (.w4 41024988602238446 274931926895232422 111118313874460542 185286626518566542)) (.seq (.w4 248757305403576098 156712965011869186 109286389971493126 120965660150009314) (.w4 194574330217829710 196541708577213770 326025218794394118 155026516129944790))))) (.seq (.seq (.seq (.seq (.w4 115485522489447498 248792885097341530 141234027669819653 198938296148104262) (.w4 187675246810828106 274931935485428546 155732097683099518 59042767387563418)) (.seq (.w4 181204470685304458 155028066594658518 339961352702202954 7257319061427346) (.w4 352739367653638 189648024274928782 156576393732625938 196541699987016790))) (.seq (.seq (.w4 136733296956477958 182751152794440914 185291278216929882 96901972046414031) (.w4 112380419961981638 10633271776058194 251154532804264494 182473397137244766)) (.seq (.w4 108582414781191230 20764743276366874 50876952118624270 141656446038376450) (.w4 90714388804341198 353005539368666 185285162135913614 109284431436124522)))) (.seq (.seq (.seq (.w4 266073320763493858 138701332413880394 189647040549817694 58900440718972434) (.w4 120686087961515218 156433448540636806 155732101980169698 59181924293612954)) (.seq (.w4 223707767662384594 182752359710663730 339960845715444066 98172405166608174) (.w4 69458097478376342 224970694297854682 11892676654731266 67063429787225898))) (.seq (.seq (.w4 58478498845231050 136308421624923770 297452089925504466 125048593559652882) (.w4 191899256951473798 59181924293613078 341222814519465174 182752359710528942)) (.seq (.w4 309417306086512146 196541674216426602 136733296956477958 195318824087790642) (.seq (.w4 156715348896189561 149818331371866458 19640123200315674 195273993323876110) (.w4 353005539368666 109286351346140302 109002956459413866 198938296032757382))))))) (.seq (.seq (.seq (.seq (.seq (.w4 20760585621409098 139549609961259022 59042767426884878 182330984761984650) (.w4 148689377841978762 156435656244270222 162346690885527010 187683390221915166)) (.seq (.w4 182752359710527334 136729994274480730 7257079678043030 196541691396820326) (.w4 136733296956477958 341222814519469106 182752359717081418 148699531229073770))) (.seq (.seq (.w4 31033493436206290 151089714743674302 278027593313099482 310540740779507810) (.w4 182611428780740654 58761215046784066 107315670059124354 119703304961199470)) (.seq (.w4 156435445700953750 41024988620334562 198797489900297862 111117025388859722) (.w4 162346690794555022 187536876002546718 309416945271771446 41065816868725810)))) (.seq (.seq (.seq (.w4 278027949795774597 297596168916246246 109002436973235426 109286892452775558) (.w4 198938296092003306 187675246810828106 493215034708318 189648024274928786)) (.seq (.w4 156576393732625938 196541699987016790 136733296956477958 182751152794440914) (.w4 185291278216929882 182475746709898383 216665996959880254 274931939780527418))) (.seq (.seq (.w4 185145807543537534 58761228117020430 198797489872111234 187534500732275798) (.w4 41034583834431774 59324504396731726 181204470685304466 182752359710660822)) (.seq (.w4 156435656244269410 309415541013554658 245064794219554238 278031480250368638) (.seq (.w4 240879639676001834 129412258887308422 314768453224697054 41165730380711054) (.w4 139544494729535110 187538430748988750 155025678650643990 115479887492354378)))))) (.seq (.seq (.seq (.seq (.w4 58761227952919698 59181924293609090 196541699987016790 136733296956477958) (.w4 309416945345438770 18053108293772734 153338198839329622 182191355423562586)) (.seq (.w4 299000928033379394 58618957149965346 493974968271390 189648024274928786) (.w4 156576393732625938 196541699987016790 136733296956477958 141376461681005778))) (.seq (.seq (.w4 156433427183637630 182752359643424226 331900859830968922 185145725894459994) (.w4 109291784492094530 108582496604590430 45669896993965702 139549609961259022)) (.seq (.w4 194574330217698574 58900440718971234 223707767662384594 218784545456596018) (.w4 155028066596492502 136736844718871626 13299772109521499 314909598709389794)))) (.seq (.seq (.seq (.w4 107031506426339962 195138495516051070 59324504396731726 109291784492091026) (.w4 108582496604590430 492725145241222 189648024274928786 156576393732625938)) (.seq (.w4 196541699987016790 326025218794394118 187680117496288402 182752359710527334) (.w4 218815782897787482 218784906145766409 198938167307865490 156434470832639010))) (.seq (.seq (.w4 58618957165302114 196541708577213770 136733296956477958 309416945345438770) (.w4 156609164505851326 216250162510765225 58199038323789202 125048877035751026)) (.seq (.w4 162346690794292870 339960845789893662 249319791553881570 156576179047828678) (.seq (.w4 187683390217719158 249355169141561558 154323159381909481 223706410510130094) (.w4 154357364692165682 0 0 0))))))))
def a12 : List (Nat × Nat) := [(820,2064419),(1112,1835043),(1771,1090003614868021283),(1096,73148314076395168581812259)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 154359563541352801 58761902367904109 181204470685304450 341227989936576726) (.w4 155838712699227346 223706410445250042 194575107572835378 115485522660364134)) (.seq (.w4 288833221200122210 317999557142582866 109568221656195094 320534365074036246) (.w4 125047030131921186 59324504266049158 181204470685304466 194579527070324950))) (.seq (.seq (.w4 339960845778095974 233558640184337890 252698470598746715 139544679332253830) (.w4 198094850441023302 200770804018782226 131102624858314322 106751173826121002)) (.seq (.w4 162346690793768566 326022564544189470 309418495779083342 341222775843654698) (.w4 320539325911076050 339957341043758154 55530651446907234 137580092853125578)))) (.seq (.seq (.seq (.w4 245948774845845118 109568221656195910 300836163292042774 58618957165301390) (.w4 119699005574417370 162346690794817174 326022564544189470 339956980266505626)) (.seq (.w4 156573979947640290 18052841976175086 289153113507702150 309415596714431546) (.w4 299000928016866222 58761215101439006 181204470685304450 493974968271390))) (.seq (.seq (.w4 223987971433628818 182751943096603858 185145799098836414 233563811421556086) (.w4 106753557686588630 21748482918026450 296890346877944778 143069666460768202)) (.seq (.w4 492725109984630 115057030892553362 219207762901404650 185284234399127774) (.seq (.w4 58618957150358542 223707767662384594 341228415314628398 309418495793237202) (.w4 309449810428761298 106758827654582605 138707208029933922 326023346336503194)))))) (.seq (.seq (.seq (.seq (.w4 181240230527310038 244253336342305389 323634923559126670 157703663840207126) (.w4 187536974726369682 113226661733274838 162346278547557758 146266265712008698)) (.seq (.w4 61860072643175654 127442604068642206 70020686698974546 244251687131876830) (.w4 281971193664702078 191905441926551262 138983997264433034 141374262484077618))) (.seq (.seq (.w4 181909291940121982 270009825825199186 120549339500090566 122375058055956094) (.w4 140248843690121878 133915072539467166 187118730814362706 124908517494657427)) (.seq (.w4 128992674912607218 112240283931285663 269725198399250710 221741789457882958) (.seq (.w4 185004279755772314 187679163896107410 121530276598321006 270009825824935646) (.w4 92964576933024966 126597376034016890 297175438022091030 158967814345791646))))) (.seq (.seq (.seq (.w4 187679163940017290 141374262456422254 146269667276557694 157838981010105574) (.w4 92964577971081598 216247130260705114 58480289856949726 139972501184644750)) (.seq (.w4 109849851116328146 121531135594925950 183316164357197534 124100990767796742) (.w4 239469670628790689 190918634374369170 22870526908764562 133915072520192618))) (.seq (.seq (.w4 270009825824940234 112629374590981318 210340463596736138 13304208944073934) (.w4 40463258413375622 239473213770367098 138983980040523346 183038116764127102)) (.seq (.w4 197494161712025482 127440018573429102 109852209000025210 121531135594925950) (.seq (.w4 322219627487399646 183033512526414610 55522181501259618 194860585563259002) (.w4 30189035360261539 295343647436645538 224798982466245714 127442642798447030))))))) (.seq (.seq (.seq (.seq (.seq (.w4 73117959448110282 291820206638434014 194855461561635262 245378033905372762) (.w4 117875100540536774 121530276625978578 183038116765701162 112945470149169034)) (.seq (.w4 297169008523283758 62282624336334302 140250763445208710 109849696473911110) (.w4 187679151132317222 224830807179036395 69566782617754234 73115528509460250))) (.seq (.seq (.w4 127441689335238442 130396120014985850 115199460449392642 131241476841473770) (.w4 70582262144896526 205971116001265534 187679163896373502 121531135594925106)) (.seq (.w4 199501400733585118 162346278697897826 137575166386576890 158543488860327827) (.w4 321243416934684634 16404436513785094 325878232002266362 352314035865126)))) (.seq (.seq (.seq (.w4 4573970519228438 242842667157749902 161500788342588366 139826210289552590) (.w4 121531135618913478 183456871780520982 184722224981811402 158229051000951946)) (.seq (.w4 158969549512575450 56648220194186430 45529945445310206 17242032696656410) (.w4 211129855181238 4433383358791682 34269963040260218 141375048334902486))) (.seq (.seq (.w4 182049484011408766 184722225086403678 183034006461682826 187118730814361414) (.w4 271560909152687134 9044280986504322 42722609045380758 70375193903382)) (.seq (.w4 13309225333489790 181063020223598662 9822025587168298 119002507952982157) (.seq (.w4 9787674341214182 113227568016199794 139968386584617162 244533196451389455) (.w4 159958306737688214 233986174314942298 183034813822734746 141372196516987418)))))) (.seq (.seq (.seq (.seq (.w4 121532467100192622 132085565631730718 136173671243648642 146587811746877274) (.w4 17241646114080478 4443463642841094 88742397563437178 161505079014916454)) (.seq (.w4 295341817774805462 180923627056469086 133919960165585414 187114762245049726) (.w4 113227567944241006 33574297426957342 239783216143074254 331652759750908785))) (.seq (.seq (.w4 117871252187844622 58196753296592174 157984189494136294 270713410217119130) (.w4 180923678720335490 182049492602000410 161077407775006922 181205102033048018)) (.seq (.w4 138134864902135427 15095116927669406 196118293593522886 37647602415115930) (.seq (.w4 33431971872965574 184723560673247286 11611021159502986 199601298437243718) (.w4 125188347637473434 118995348242500582 210334532202859822 294642317806342258))))) (.seq (.seq (.seq (.w4 44825390446879658 774066941003022 4433383358791686 38779128848655022) (.w4 189362760897069638 185005065759429734 181768009034830870 6970648276831386)) (.seq (.w4 161219077272830186 57496179685525082 43004809652543266 185708774631214974) (.w4 183174739635019978 40321390278317138 70499778369974 57496179685523654))) (.seq (.seq (.w4 53560121490474450 185708774634226886 139972445327529002 160516029775679266) (.w4 194960865448498262 183732934965664182 181768009034699906 139513103901070418)) (.seq (.w4 139583471445541950 159529295335727725 250728751198964386 36381763927347686) (.seq (.w4 185430198762407514 136591404126114970 139972445208117982 241440914491998407) (.w4 241472130326924582 0 0 0))))))))
def a13 : List (Nat × Nat) := [(1287,35),(1384,2312417549413718810440702707728392),(441,737773714362700079122403738121483454619786),(69,1348749489425083233355401292563492753171380606725953519621),(987,23101285452818256739832812046807628163658906104930701381083148),(1703,435608287521828183394452133922670628790282),(1952,37303735697297041774934525312110802278718921781355370964115809227734529391975609965699077),(237,94904919883652308498898970),(82,217222672798319417763397478803310506867441830564025447909397970950),(1645,19406492705890022596613),(991,2843688054827490480894404098202738808808677381),(49,26515857142398968672043859232519800721380170304659545737404438),(1715,416098196668922228516244484172987159438222524377170016)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 74522761439681229 114212743211588794 241473418818292954 131385371134463609) (.w4 74522757144708726 188699540796803110 74105209024879801 118434206425482870)) (.seq (.w4 100705041110338838 66639413487406778 245802320700446446 183883035469221674) (.w4 187537425590062986 146583684171500718 110795801490166866 310118670042203774))) (.seq (.seq (.w4 132652450966998294 115760069668573106 58197280605833062 233274553828842622) (.w4 31877966825591234 94788732299186666 206396395166828418 138275684002372566)) (.seq (.w4 144611254758867142 154745766994841670 140813528776643734 24562860212687958) (.w4 139969018049397470 7007211231583914 230882179789686729 159671544652569726)))) (.seq (.seq (.seq (.w4 36100284835632874 136591404125983894 187114908166324922 132084273006220374) (.w4 67632195092547706 118579286247901119 70440897535478862 188699502151141326)) (.seq (.w4 250728781193741721 159668795939031714 185568037077977022 51299602759226530) (.w4 24000605030158354 70868444470911598 155308296011324822 187116553300938870))) (.seq (.seq (.w4 185849511999116858 183175396804071330 295338368912661322 325601700495957674) (.w4 183738393963070622 36668413218886738 185849512141062826 233313161390527538)) (.seq (.w4 137997980004326357 185569424354903938 144754607960954018 256077646746064070) (.seq (.w4 58761283785530282 310117200992732798 144752984494114662 187116544699207798) (.w4 136593233779822498 183038116619027130 180918219779149706 28612710281451198)))))) (.seq (.seq (.seq (.seq (.w4 158545661893870422 185849520853295418 196119022777765958 183879135667357210) (.w4 55944489676510362 109850524218529470 295341942251261206 63271702819475338)) (.seq (.w4 294357308209305042 43843951754806210 110693649038513606 58196736048695418) (.w4 74382019670115982 139972445387165602 187537223830673086 196158460170801618))) (.seq (.seq (.w4 159250770972710633 144611254833716410 256076758610677830 13731570945038014) (.w4 139972445169975674 181064450446136426 8237311505142866 161742772194443962)) (.seq (.w4 183175426849313990 161928562936683631 56226359660319234 185708778850424458) (.seq (.w4 161638326210335038 264348085048776194 110834764488973418 161921712370158910) (.w4 56226359715500546 155311319691628474 255971897020453326 71011677228572461))))) (.seq (.seq (.seq (.w4 32160300797202846 105628435059114858 159108672028877998 255932808367768854) (.w4 24002040462905170 185708778971926962 245803579122193570 43281096403518138)) (.seq (.w4 258750096626225650 183171548518224334 161921210107593947 20337965177967018) (.w4 255933272256743046 185565421469637658 141515962064508062 183175890706433230))) (.seq (.seq (.w4 162168704202642630 161919569434706794 20337965103780266 138000917781881558) (.w4 24002040464215898 138419251988464858 183596372189453498 185849520755381398)) (.seq (.w4 24564277492519986 55944502427190270 161641899635970166 44302834789455362) (.seq (.w4 138277625315791281 182049492605932694 206396389690545238 185849512121141910) (.w4 26389362764387414 159385938046550890 182049492605932694 203298426551468730))))))) (.seq (.seq (.seq (.seq (.seq (.w4 35999202696171638 278458400226875249 196547532764153822 110834626884344898) (.w4 58338491476282074 70440897535479102 162201052929394638 242282805432618686)) (.seq (.w4 198656679496454050 148273148157956414 160374785646986458 35994362292933718) (.w4 261002557712306601 263675633915466170 254529745845296474 110834648410687442))) (.seq (.seq (.w4 58761541427464922 105767458811348598 245802320560851906 198515946248541702) (.w4 160375107615397390 203300892003471378 162200893802185727 278456957027291590)) (.seq (.w4 250028216395040734 131943545201300946 58338671881292930 58478202435341630) (.w4 185424872969538502 182049492563989666 198515941963930442 187114908286916110)))) (.seq (.seq (.seq (.w4 127056971788391510 159387071787763761 28641025949241758 196542065263579590) (.w4 119276801736121410 140813528776771642 146723571291855690 250696617394115782)) (.seq (.w4 253121245595894510 260999456779345222 105487693300830722 313775327770647270) (.w4 44268144263365850 148271838232383562 183175512771597510 316730617363366586))) (.seq (.seq (.w4 276197572321547370 158506948269637798 161360351530125814 105487667531023118) (.w4 138278793750189766 185426500855994090 27554949099754658 159527491516310301)) (.seq (.w4 185568037041013998 125892506226233830 59323331803417186 305192651624482738) (.seq (.w4 187537000520947506 208962019630847190 208926409957642689 158542152923546854) (.w4 136591399830882806 144610679218311282 26952772070642154 161076793611453678)))))) (.seq (.seq (.seq (.seq (.w4 161219115880615614 95359580698250166 111957511745636198 185423786315549634) (.w4 53552179857659034 144612242664133074 44266830045973342 12737152878444662)) (.seq (.w4 6974320379760426 199360649187005522 58337860095251726 294358453768391758) (.w4 58202985242363598 66640040500862394 154748369738209162 102392112827929810))) (.seq (.seq (.w4 50635897190027378 185848073271449325 27517724718304019 245802320622716318) (.w4 212023060048973938 183174739653888786 30756064359060562 61298093499945410)) (.seq (.w4 241160521934900206 58478219669210806 140813644868422738 160516828657294154) (.seq (.w4 139828847392134230 130256628067109871 58480281266626698 161360411878688894) (.w4 32159446132921822 61296946614965714 113794293355189554 154748369738206190))))) (.seq (.seq (.seq (.w4 160516832982798450 107493842484663382 76494769903044325 30478627828470210) (.w4 188241229138953106 245806057432483534 148131796543410478 20341417334510674)) (.seq (.w4 211881974641269190 188804264861041554 61292496949682418 199360719079674326) (.w4 185708778879001554 160515828014714786 204849000042665046 269170194084438995))) (.seq (.seq (.w4 30755979635263790 296750756046111634 293654767432304682 188246236942239870) (.w4 159250770985683950 140813528801281894 154748683191786314 160516832982798450)) (.seq (.w4 146582984035210326 158929353862616146 138418440280278306 204844735228223562) (.seq (.w4 160654177381059062 196546737983133146 50597298235704062 135743014997135266) (.w4 144612242631495982 44266838672609738 14144527761997942 47153514))))))))
def a14 : List (Nat × Nat) := [(1715,12806838606782638562455135835160558496778269073212378702823452),(495,2843647219447348207240429546127085564140257304),(1340,1012712030085679049580609773714),(1657,93094815192619679157067781),(2203,37271748641060896694199305868476445957862960857110),(311,1307341456465837991953774919710),(1393,718744985484593609960088035835837033988101),(49,19480775114977578196997),(1819,123153020616709),(1838,63474714040952982675248127672555503678),(1818,2241483538291777799457434441273834247012483077),(915,4259715950019382433479812608546870588606709765),(310,93094815251207162417799173),(2229,93094815251204963126108165),(314,718709759035886422958659677296492730843141),(195,609837181972669128164982183527540129792005),(637,164433392377812534159351813),(191,1342000150419588060869916057746),(708,93094667677254572741386245),(359,5887957581892564668502198874762141846865059845)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 136585945096854637 161040416335533142 45814375492295946 185568573938009378) (.w4 261602057845675166 255371069759883189 34833582930465206 201892829994487646)) (.seq (.w4 159954991141951078 71004225567923242 245803566199015398 160516828647854382) (.w4 34592489258685526 91269947015762401 138418538973827002 185708778839547146))) (.seq (.seq (.w4 159920954604982730 107322009432425314 189649622030290146 261565524998690326) (.w4 159250771130781522 111113301668464486 70161290902833654 59042612727973538)) (.seq (.w4 58759677412574846 58056020034651786 185849512039745154 135743014997135266) (.w4 187537116450328878 99718100549178582 44267525829235146 14144527761997942)))) (.seq (.seq (.seq (.w4 136585945288212842 192888266579477178 191899106672975398 198797777718416654) (.w4 107351167992534226 137996017364963757 89723423888710922 58479671362522238)) (.seq (.w4 74100089413109366 50597397023361078 146582507350199058 44266662553784434) (.w4 14144527761997942 185421853747511658 183034629212673186 24562860212687958))) (.seq (.seq (.w4 56507640253220406 206396386517520870 185849516460281682 50631876974285906) (.w4 189650686956739273 187534964558863674 89757663345444566 201890089619890513)) (.seq (.w4 76354251580184878 50603108439657714 183033993478477502 75789042480350623) (.seq (.w4 50598251885303622 58479658627434470 160229830301387254 140817952433701270) (.w4 24559144964266826 187532915967988014 136449154806911442 192918242353287638)))))) (.seq (.seq (.seq (.seq (.w4 260438907673579969 62420363914450782 260861803195077030 185710746133274778) (.w4 245803549019149474 183174739679318318 60589286307861586 62565743396358118)) (.seq (.w4 209633340219397586 211884512851067842 144615601348740302 136593233622270370) (.w4 143486591746900806 136454660954849478 136304508896351338 281517994095609482))) (.seq (.seq (.w4 14428949305429786 58759956769214942 71146273089849406 14851973516169122) (.w4 160512984644392146 183029316340618326 114216410212699942 118438428500500006)) (.seq (.w4 140810595195620462 143486591822011210 183174739679314118 192883057981198806) (.seq (.w4 237637556663453322 203297219901594562 16824802219069862 28504265598635834) (.w4 98871158766375362 111960891984382758 185849520653669738 24562860212686754))))) (.seq (.seq (.seq (.w4 187532915967984454 316735303319228882 8238668715462438 107173394908385058) (.w4 158964911031096683 28640592305524574 158545661889159486 206535328712690478)) (.seq (.w4 140813528776773466 187533603052002122 316735303319228882 8238668715462438) (.w4 111994938066669346 196542065062386377 111964705899615778 187537425778937762))) (.seq (.seq (.w4 183034693655529174 28326837320617766 83536257210188802 14713490807000890) (.w4 139687693228115694 73541615031360622 185708774749446198 136593233740371106)) (.seq (.w4 187537425599890246 143487459427682006 136454660954849478 136304508896351338) (.seq (.w4 187956820572411975 299427358167605326 100699715324150570 138280885267139322) (.w4 58478219585591366 138559474003544194 245802320700445854 154741768265207594))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183174739562009810 316735303155126254 8238668715462438 111994938066669346) (.w4 62424173694491461 189649849563023326 111957116642468286 192882503822411830)) (.seq (.w4 245802320582215354 187537425563848490 183174739562008354 136450580571951086) (.w4 157980594681320811 161216332971708242 161083412321603514 102394432146448506))) (.seq (.seq (.w4 99721785528751374 14289745015013562 140813520186573214 24559144964266826) (.w4 136309980660172210 143487459427682006 183034006438346950 59042616987158398)) (.seq (.w4 114499117668865386 29907641989272042 158967874358674222 185711282971543522) (.w4 136446874135631010 290664861513619042 158545640538049718 28640600746689374)))) (.seq (.seq (.seq (.w4 185849520731521830 204844735054774759 221595399531727730 185562805759447054) (.w4 55944051544102046 160936803613450687 140813644804202942 6970884519959370)) (.seq (.w4 183034693655532754 181064390270985002 206506355971916010 263258772849100654) (.w4 67492900714515618 59041646326779182 24562860156851562 143487459427682006))) (.seq (.seq (.w4 192921497917653190 304771250901161709 185846024585157946 183034693655529174) (.w4 138276624758376319 136309929044943318 183034693655529174 137156381243253207)) (.seq (.w4 203296171808200458 138416344180786098 256072287546442214 234125352597132506) (.seq (.w4 207804916841649702 71004225540265426 140813528776774794 187678163165584202) (.w4 183034693655529174 65374648745107219 62421296025641298 196541661538484622)))))) (.seq (.seq (.seq (.seq (.w4 114215616628726894 304771293963947190 245803690794622738 61577373521871686) (.w4 136454660954984914 136304508896351338 116886167095412566 59041173920221314)) (.seq (.w4 58760167046450262 6970884572384338 116921836739826770 234404787346937297) (.w4 132796053295766023 16818999618245098 89300687436059034 70866206800287426))) (.seq (.seq (.w4 188382881556142826 6547336239979014 14566766133186330 131098793671462138) (.w4 59042612684458046 110693425522869878 185708018769661010 245803566199018658)) (.seq (.w4 29485253296066346 183174739562008878 316735303155126254 8238668715462438) (.seq (.w4 312794923163553570 74381564445920274 245802320593363414 109429468307329326) (.w4 312829838017368530 223985883931550509 154748369738212026 183174739606574290))))) (.seq (.seq (.seq (.w4 158508936729662546 247070976684925078 70863118590740150 223990187484056662) (.w4 114493419408397582 211684007548126 199075099458077778 183738677430130194)) (.seq (.w4 181064300080731266 136593233778775086 6970884536861370 183034693655532754) (.w4 293512217466541419 212899399009974 319264179995873690 212163677285192974))) (.seq (.seq (.w4 184723560675743250 181767991854829474 187537425778938934 183174739562009814) (.w4 44972036879651922 137149900078908702 60029390096765410 60453234699477178)) (.seq (.w4 182049488306505558 143487459427682006 31042117919413330 212202619745014890) (.seq (.w4 278453972136564413 59322863625246614 60030979143566974 154748369775692102) (.w4 56592086 0 0 0))))))))
def a15 : List (Nat × Nat) := [(1858,40926305633358320363839926197727623525738773807168),(762,748699973437016976735061288328524003950602),(49,2377963827384950789),(637,6044234313887852336137227732925799153290854545),(1929,49148188958313422245231533037808799749505595621521),(1574,20792286735234370119427583802634001999643166364484882213117978),(121,37637168657331694799566643034768528875904261668890),(479,68461489307359281570688193471588491269),(2165,560836520426169644230729351348149988253701),(1665,299351346419810496249913931954028688638068974844739592),(777,51179740480399692933092267732251860997),(1370,1307325133643114045558485164037),(1412,1336491025878274464644791580825117189616150412505267961861),(1492,225444570688698983630470456419141538401705845944628457874269536261),(1507,1272640143560250753831051427850),(431,86398242422012818908766994992236823182411296445565943940520532802265092972549)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183034693562601937 82973404874904742 95359038497199270 158541727864915814) (.w4 201889780473077630 185849701183985246 143486591923720098 185990180910994642)) (.seq (.w4 70445390187008470 245802320722986630 160657433007034670 183033482418132498) (.w4 159245449666402131 315188075687642982 160516777053456446 212059253734184022))) (.seq (.seq (.w4 60765444353237545 30755979774988737 60733086173168530 205693626936006250) (.w4 212022819421752402 62562664999491218 198796605202699442 154748369738208418)) (.seq (.w4 183174739679317998 159215695107265618 307724371695834858 110977297272870506) (.w4 140813528776509394 183174739679320906 34701262553715794 212448077101072862)))) (.seq (.seq (.seq (.w4 58760519232463614 71289222390159242 210054856818889914 188381506940114078) (.w4 161359003056280798 160514591073701046 210088928897209430 158545661946567969)) (.seq (.w4 26248523006939574 60733086173173482 59608474752192906 63550120971540830) (.w4 58761129117550538 226807342507951734 99718920947046162 12877860438347790))) (.seq (.seq (.w4 114211944431688814 185849512168066230 24562860212686754 187537425602118470) (.w4 143487459427682006 183034989996736710 203298405068740435 160660503907213054)) (.seq (.w4 245802320735969202 160516828657288758 137997335865660502 185427226661426922) (.seq (.w4 158512432797258914 30752071216341706 136312871202918850 204990148811523798) (.w4 158544498010430686 159949093994566122 186695113810449722 73543865471538926)))))) (.seq (.seq (.seq (.seq (.w4 106047714032027658 245802320700443014 136309984985682222 183034693655529174) (.w4 253505611757325074 65939595715350150 90146615647603814 137998031660058550)) (.seq (.w4 206538562759623522 187538374910480814 330809056428623574 189367876321742690) (.w4 69847235473380822 196968117232142998 116463374753504295 59322627409775858))) (.seq (.seq (.w4 282961273835161654 107601547422142914 183879603953276238 61578378638462882) (.w4 138566152777044434 199536353164726286 129728737781687133 279159012327752461)) (.seq (.w4 129695451892617686 55947449000333734 183174739679449390 137995287121170274) (.seq (.w4 185427226661426922 263079622141088930 313213880998495902 161360368793487874) (.w4 198937321049228130 154746540099311342 59041397227197654 59323842885519426))))) (.seq (.seq (.seq (.w4 136306437236525126 143487459427682006 198968373727007826 312649320499061389) (.w4 185849520753807166 136305264669425898 158928817097869014 137149195706762994)) (.seq (.w4 105034893199217690 64248619892543090 130115107652996962 93668046356023086) (.w4 44404226041644734 64254546996692586 327711079385338342 161356537753569862))) (.seq (.seq (.w4 181063076056732822 154742434191184950 138566152844940502 59042694288968074) (.w4 74522310511888450 160512984644388906 137712381920351318 157982046278059878)) (.seq (.w4 204818232004642462 315328602724573146 311241902685751810 60029454501348958) (.seq (.w4 185849520753810606 154748369775693730 256076238952272338 31073386288456890) (.w4 158969253272164029 62700460234969558 8234962292638578 66221216718586694))))))) (.seq (.seq (.seq (.seq (.seq (.w4 106329442397652666 136306501661951638 143487459427682006 95350397925397586) (.w4 31070916778828899 56790782829203937 204844481797885882 139408065084719986)) (.seq (.w4 55953152739837890 138566152844940498 107740326301468558 73537611906091982) (.w4 160512984644388846 95351682120619094 112103497774208534 154742657323435986))) (.seq (.seq (.w4 79589856537287498 148130585280579206 161040948911476750 160653245322829062) (.w4 185563458840762062 125892506392433822 105490141492874942 205127992691198478)) (.seq (.w4 283801996625385106 66642110639968706 106330164082446154 74522301878175578) (.w4 196542082252605506 182048238475089446 187537425602124618 160512984644392150)))) (.seq (.seq (.seq (.w4 99716739033011286 79589199350661818 119419179897915958 144609979100499466) (.w4 253366523683999726 261984645103160270 91699087314847814 157978631838832554)) (.seq (.w4 206395737953207966 66645357759893934 189651507410572614 126461513323714442) (.w4 80434281444084818 144609979100497874 330811281082483042 185849512121666322))) (.seq (.seq (.w4 24562860212686754 61576811005940014 6970884563341778 206358553305878642) (.w4 185426500855989266 311206891208905890 189644682600850102 118437629702246810)) (.seq (.w4 66218837357699862 74100089412060798 185708727328901174 245803549019149474) (.seq (.w4 61576811005940014 143487459427683382 136164041038468178 315890174133733422) (.w4 154748369738204914 183174739562008354 80468692804636654 136306506014327269)))))) (.seq (.seq (.seq (.seq (.w4 137154551552969271 136306244188572002 141653207643756135 246649910958166506) (.w4 62703454027454098 140391432169395814 316029644538846434 84375442234346622)) (.seq (.w4 59041152388499290 91974218599303226 245802320700051906 109988226372538670) (.w4 143487459427684830 281657056650924454 115062780572703586 204851933518431990))) (.seq (.seq (.w4 118438535874676174 58479804508218134 73959811485992566 201749365201111106) (.w4 245802320602272166 109988226372538670 143487459427684830 91939219977737298)) (.seq (.w4 136306505955870722 58905783737813031 73396870122506074 109987466050734318) (.seq (.w4 10912066932772878 72414327591076190 61578537546094418 136593233780477730) (.w4 42996202511073514 160515827837896178 183029316340618326 185563188231308487))))) (.seq (.seq (.seq (.w4 56653089371559074 27797992606865106 111537846253454982 140813520186580010) (.w4 192921497905994570 58761283785532757 307724663690692222 115759739019892563)) (.seq (.w4 50458712512730770 210054105282052886 61577519589164930 245802320700183702) (.w4 109990867650544350 183034693655531998 132651016422459631 249179023856308118))) (.seq (.seq (.w4 141655591405167382 65803213323830902 80436295981795154 53558115610724078) (.w4 109990867777425710 183034693655531998 196545913359992835 58478219614816210)) (.seq (.w4 258572758377105238 203300183345534578 280708860050873342 70160904371250358) (.seq (.w4 59040783077281454 161075848625718910 58055994265375190 158965765646386818) (.w4 329542827032119038 234126181662008398 334781119432952374 0))))))))
def a16 : List (Nat × Nat) := [(2015,2620620709323548266930899980010221050149298192),(431,1010224361172387946249028051094),(1506,743227869055227851413469705391971802963973),(1801,1010217409406108727120533446680),(1417,198307003994621363939658898503552800852011058439123088844702023685),(921,601691340101899068022308498110065983832203),(234,3236950873043836143001691817099789409454942660462415085578),(2221,4393521785496828621907803011394587097976627205),(220,1109271353408049005721317277849),(898,48232007412012222706805127375092466147567616524293),(514,10709657024798779686764075421016069),(260,93094667618667089480654853),(2211,2531917621967154299882058827437204499329850508496940957701),(371,5285910940757749579747654793066066552336564363),(521,308323685808123640760517024695214938461462541694935102),(305,159585587593888901519122437),(437,93695994064038778567467030),(1370,18882901429176705636165263745017933346016043497162016179863557),(1492,22107721397949117537595775485426506127721307979921),(571,1779446992827067315910809034726126677728829684518655505630046869176325),(512,14577229765239335451941347612476427025683706781020327258377885720546295813),(653,66631285653226915443279428998677987352),(2378,14355402445244488748782636450120013410318662321403594342906036302652108876143213059159813821556002653683304300549)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140813524481680681 144613492473142090 183034693655530550 50458712729625899) (.w4 118574724841937834 111536252725432806 196546312781497994 159531949650806658)) (.seq (.w4 334748937211283694 140813520186574850 55944717160880970 183174739679318318) (.w4 5849034778022366 183593323025601558 72168732893844582 248617693090615689))) (.seq (.seq (.w4 260163510235106402 118574600365474858 58196736048828346 58337486599030406) (.w4 63971186433918578 245802320710665982 160937546504409390 183174739562137286)) (.seq (.w4 44967235152614482 141653620035490282 196546708095831246 245802320700314774) (.w4 160516828657288690 183033624209069142 103374015490857895 37514144911266230)))) (.seq (.seq (.seq (.w4 330664496373110418 46096447375869558 160655246784661450 196968190380148674) (.w4 224973726451571622 59605244834423926 158548367766917514 185564579624060634)) (.seq (.w4 38217729379996830 146583817310111286 5849034778021730 183593323025601558) (.w4 160936674585941094 183033482495857106 185423180804032515 118578688054629530))) (.seq (.seq (.w4 223000339260311174 189611037008926162 112662814296579910 58478344168737870) (.w4 115765262263979298 33712832690327974 67629231531688878 95778271252518366)) (.seq (.w4 36241013558021218 136593233740367874 6970884536862130 36667705765991634) (.seq (.w4 148131117797802682 13582437092360534 13022630922884194 72168732799209542) (.w4 72272855677997505 68330359212281694 106610668283037506 241016571724236430)))))) (.seq (.seq (.seq (.seq (.w4 109990867775853726 45814967039660014 117590494530569762 110977760947801386) (.w4 115623451031310806 140813524481675142 183174739679320906 69422295691104734)) (.seq (.w4 68298869698139614 196686637955221230 58479679903696858 245805378654375222) (.w4 143487459427684654 241053718920237170 56648722439935877 115760112678670822))) (.seq (.seq (.w4 29488672300666758 325600699815232946 109991954400478366 143487459427684830) (.w4 24559810619179206 211847143553044494 204845143082992646 55944717267045594)) (.seq (.w4 263817259353477606 58200884993524990 132647412944671210 160939680998821578) (.w4 44970464930664562 161357547067614358 133212080789721570 248618771414320770)))) (.seq (.seq (.seq (.w4 208508595568314110 43844596115245946 61714494622860054 38214396583153570) (.w4 109991069516105138 6970884563341778 241017868757436334 9361244208565346)) (.seq (.w4 41588325396713486 12037575878579298 42999775913644510 77061257845249106) (.w4 118998414876675030 289573586604860354 56647949346342490 161222148106424250))) (.seq (.seq (.w4 183875729769172066 25829497552049306 6970884563341778 276201841500291338) (.w4 325601700501717158 183738393845367966 42999775913119758 106610997888783442)) (.seq (.w4 111542764069260598 161219708608909750 57211543699921878 280429407758517270) (.seq (.w4 114068002897727262 276201734014963586 13018503438078066 183738393845367126) (.w4 185568037187949690 181767987564450974 10062908785759282 183174739554534110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 42999775907483630 189609851592053842 62425354705635322 110833102373721554) (.w4 105766007112140410 44967226583780290 90991624652657122 105210655030446870)) (.seq (.w4 102394801353591734 245802320700314774 187537425599890106 96198593914540498) (.w4 236905760874369482 30611281031568926 25122107693531934 159530794365295574))) (.seq (.seq (.w4 101967430701749898 161076832186208094 204845130193506794 185708778931167778) (.w4 25832830404727970 154742575723643682 256077450111947986 5849034778027194)) (.seq (.w4 144610705026651158 28755015596839370 15270612365673318 159955807023466014) (.w4 101546966384578982 138418431596628826 25831000790471834 160231337769501474)))) (.seq (.seq (.seq (.w4 161364161283785507 91272343648801250 138274837957905338 96194363328369822) (.w4 330811281084452878 105448030398386634 280424369852582678 28226144978933486)) (.seq (.w4 185425946702455330 245802320700445854 154742502704615210 160516828519665646) (.w4 148126496553505878 180918412800892586 330811281084452878 34833405901378642))) (.seq (.seq (.w4 158544832949589694 89300687386251686 161359745976961814 206539705453452950) (.w4 185849520755250282 8238694483301402 53551514137723166 271281604364014026)) (.seq (.w4 183174739679318130 140815358430351662 204844816659415843 50740788773064382) (.seq (.w4 157982669000868758 158965756992754146 105490480709306914 185568037042196314) (.w4 160231337789822110 271280891311096078 330811281083535474 143487459427685586)))))) (.seq (.seq (.seq (.seq (.w4 136591318197928134 161039733396413258 141654045211691546 307445963346477858) (.w4 256072231715151390 183174739679323322 183033825929138158 28257348131032874)) (.seq (.w4 137996017364963757 91309031348573334 19493007580922673 159948922220119582) (.w4 101546966384578982 138418431596628826 185571760902701858 29485292110025886))) (.seq (.seq (.w4 5849034778019382 144610554739884378 160239726051656054 28755015449252946) (.w4 207236546482602222 204848265615704778 102389643166814646 185708778928147282)) (.seq (.w4 55944051440948386 161359239300809507 141653997971638810 20337969425355234) (.seq (.w4 204849081683349402 130823606648603931 105908668746107982 159951374744097250) (.w4 34836851304891982 185563780892395042 187540204524999838 256076750053380562))))) (.seq (.seq (.seq (.w4 45992225815471290 234545318726800937 66219674873042190 106188219577994318) (.w4 89299854300351426 187540204524999078 201612037844570578 161364161283788003)) (.seq (.w4 141656334415237602 106048916652104902 45958420060767878 185707335698025698) (.w4 187536871728156578 9504670454845906 330811281083535474 8413332167005266))) (.seq (.seq (.w4 158546512350094365 28785001829959338 140813528776770514 138138567366218778) (.w4 143487459427681990 89307829047891026 263535815593759142 228489217341331066)) (.seq (.w4 94511620967439226 87892406237726346 111254777748719254 116182346531146838) (.seq (.w4 154748369738210242 183174739679317998 280387812227880018 263571798699476542) (.w4 161358577721478369 275497183436807490 8380183648735006 26313506))))))))
def a17 : List (Nat × Nat) := [(438,931005870322696227196922036280),(571,1483624068644857207746874407037613769616707663094692757534),(821,4259781291213495322213233529194261605977423877),(1397,123318403422882320981483544),(295,159585587404710229378867205),(1927,611187344640097850102657867902005248401438),(512,189339183781231778874597985502235362679516837293727774),(648,93094667677252373449695237),(2184,1307331784247565760840226545669),(824,2486805347601180752708863800950644983720165381),(826,15769642871629707152031392754460847145456343336785206097084421),(1872,114852638899397675673419836),(200,89361505503421216533467454535188134808426330612270185715538679649517341637787607232069457398357661220960042310334441065688416261)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 307447195983086369 148134635501980194 256072231589445902 146579363592999370) (.w4 185849464881611974 181908750818153494 8233321437140050 53551514137723166)) (.seq (.w4 202979955773212214 34873964097373474 236933586833968077 34837383911642782) (.w4 41629363751424514 159667193819759409 70165689106895262 58196856401102678))) (.seq (.seq (.w4 110698309114726022 41595557926603858 183880969823653718 181063076056994974) (.w4 200206578515252270 161641745046902318 330811281221555714 183175551391568978)) (.seq (.w4 132786806109275295 66084301797265822 271132564523518918 140815487217110098) (.w4 187257325149297482 187116080817705278 128706581891223386 159669899862674374)))) (.seq (.seq (.seq (.w4 203015512759930810 161642672758261026 204849124609562114 66361352958411751) (.w4 35118858994916386 313775499579825090 13159245209604114 199782974438572378)) (.seq (.w4 256077570392134094 41627379401565370 253399872971541453 55240084950423198) (.w4 200204744567626858 187115385124623918 183039199165224638 56507640485090390))) (.seq (.seq (.w4 206396390812488190 148267143936675666 185849516460278174 330811281205956394) (.w4 160374845525005394 14607765916030038 313781963476110289 295904986789121278)) (.seq (.w4 14570494027177726 143628660750227134 330811281256813042 146720165328000082) (.seq (.w4 14607224746480078 238200056791894057 58339071393078618 238239445934213178) (.w4 132786552585130497 313781954885128626 181908875376267282 183174735250396214)))))) (.seq (.seq (.seq (.seq (.w4 216532899291043014 295900949509770470 70301607595676062 14573599331387218) (.w4 140809126398985434 143627346490235722 256077570392134094 69420036538311866)) (.seq (.w4 248472415930753750 245801148096385142 256077450111815466 70300447925675194) (.w4 204851310706985815 238199983709031254 245802320664003802 198234806291337002))) (.seq (.seq (.w4 160375107663500814 330811281246458966 116781155193394258 159108616154060545) (.w4 102248884257756862 12178317585746782 185566645485243638 198233685252183198)) (.seq (.w4 256077570392134094 196505988523173050 318703296118064794 159106507550826454) (.seq (.w4 56788987599196666 54964184825005630 185708778990011598 155309880975364002) (.w4 183174735394312690 183039199165224134 159386144035079707 321657782497511270))))) (.seq (.seq (.seq (.w4 264376705519519726 110835249718040018 12174172916352634 102109572698932862) (.w4 138416997077551946 181907500987126934 200203245680137270 155309919586162182)) (.seq (.w4 256077570392134094 23963661750576314 185849512141063018 102145822243361842) (.w4 70441365686913085 318813321305065318 160093735663765806 159388321583530898))) (.seq (.seq (.w4 43700847774211098 12174172983988242 182049492605932694 183174735354335018) (.w4 183039199165224134 108025048291124071 65802543456128606 58198591524637886)) (.seq (.w4 75789471865177726 318845304675174394 136590029734875058 183175551398122698) (.seq (.w4 159353524980360378 185425860806509226 183175396804072610 146719774503504663) (.w4 296612092960641478 131949162983007142 97745568054445914 58478228204621118))))))) (.seq (.seq (.seq (.seq (.seq (.w4 140811089161292734 155309876636228426 141517134615482354 6546056607468479) (.w4 95352562630857214 244816080222884238 160374536419482378 137999406050351919)) (.seq (.w4 132788867640793902 160374536419742870 183039199165224022 144749771688283839) (.w4 96339022286885374 185568037114025670 330811281242788302 16822971551421522))) (.seq (.seq (.w4 41485099933438378 98313753600005829 205092706184794574 197385661103804346) (.w4 143628153877236458 194396657069789646 272508986646791422 66224755902587814)) (.seq (.w4 59043016404175578 132789052325037694 155309880975364002 187116080817704946) (.seq (.w4 114779489029951318 140809637466674642 187115230449834826 197389267811406934) (.w4 282427705768350110 196541794544322161 105913578040789738 162203457929807698))))) (.seq (.seq (.seq (.w4 200203245680139842 143627346548037166 256077570392134094 161891614429095098) (.w4 227648911147082314 183174580819792286 161920230742989127 270996981182696206)) (.seq (.w4 105908771972384562 282392886438201170 200203245680135358 143627346548037166) (.w4 183039199165223374 187116080922169798 314486196417503067 321102395869040714))) (.seq (.seq (.w4 66222986439235590 59041637719673934 132789052325037694 272543031988392450) (.w4 245802320700445854 155309880920837930 187116080817704946 196543130402332227)) (.seq (.w4 105906744600628302 136593233740369598 160374751139665422 162028087018722390) (.seq (.w4 244814207590278538 146723695710118106 158682503845577234 205127653173301646) (.w4 105912392579090014 162203457929807822 185429958241095358 143626775305327770)))))) (.seq (.seq (.seq (.seq (.w4 256077570392134094 144721640849745082 253402372824039778 183171853385275038) (.w4 59323541301071658 62560358403869094 43706722272909318 58337482126599362)) (.seq (.w4 132791818478487170 161921205778326370 140527002788237738 200203245680136098) (.w4 143627346548037166 187116080852963826 268741487551349315 161921527716846322))) (.seq (.seq (.w4 141653997921964546 54959309924140578 41591031176697534 185572473866493038) (.w4 155307986836329630 183175890706436082 83389613103748294 88180482744851458)) (.seq (.w4 58478236794555710 217652537995495246 187396263008077562 115760967331026446) (.seq (.w4 248021282269106294 187257831827113974 33710380263186107 71144928668622158) (.w4 271136769358892262 200206578476981782 203300041611875854 252312722323214354))))) (.seq (.seq (.seq (.w4 58337709906925009 118434219310384782 211886539051079182 243976388327837574) (.w4 244009721623156358 106610788533871165 200202455280977526 68228598666302982)) (.seq (.w4 73679689490958393 264378835993823214 144750364408874898 12314863227703798) (.w4 140812021081506158 187114659263091798 144750540509060335 74100617651887506))) (.seq (.seq (.w4 247770132862671982 70863337640369034 140812016976987842 62422790666787658) (.w4 161677779822383222 141656545045844481 118299623680711422 76351872045878350)) (.seq (.w4 115336564358580350 245802320700314774 41628702231695478 33853832057002965) (.seq (.w4 139826227440326334 279299917295716226 59041169575577730 41595996177501266) (.w4 9363980297768978 161641482892149106 161680142018217710 0))))))))
def a18 : List (Nat × Nat) := [(305,19480662524987900698629),(247,115461787237153819400298543),(1692,737772385154942132829357704116108394635292),(2102,40926595616556031223020675694649649913413706645509),(725,93094815192625180070862853),(1798,273619094443374023863548091944844067569688),(2265,419264267740104174019061209143266808946693),(709,93096623081668183025672197),(1457,40926238804632854793897648397294215085848852430853),(294,505137873230032045282691604523),(1402,114852565067384285049618477),(1800,407097264268575551012683164179871356646302724506525701),(943,39549299738567431624634584893853098030),(1408,285881051092581468455986556075875331969491906538373125),(1546,347125402873973484239121257974845556375568),(1966,2698696456553141759706417404695365398750650398),(1792,18362233107570464739653858161298522232490878500869),(617,145380746192499395095838865),(1733,653405619689085018895869345888227602202686),(484,1156296751118650568322564898840),(1851,63474714011238189827893492531706716165),(295,284369765271525068769155300600670072605952597238726661),(1148,3187680230545507070084805147140949838149169517709900045821202248945321963961913270376188625338373)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 140813528776643057 136593233779823638 187257325137106490 280424394574632498) (.w4 272683206799462274 9363980300258510 136591399830880642 140816131540194862)) (.seq (.w4 196541691396820266 183175551398123022 250728707266157386 310117119451274242) (.w4 144750540655495090 266494248906858154 185566903338995786 200203245619713186))) (.seq (.seq (.w4 58055989980894770 187115230449833426 161752023755461718 12877813181127446) (.w4 58761520187113814 161645279813633666 198655133308227490 161677779822383422)) (.seq (.w4 243970225037708585 146723768927851986 140808224331209966 155309880873655114) (.w4 159639449543316678 69315276875307990 276201738333264290 266488575480496526)))) (.seq (.seq (.seq (.w4 208785835785782902 180923712957912530 198657074531736394 187115015661098546) (.w4 28363488644011094 254533486656686406 247770132919551666 216526483474024274)) (.seq (.w4 185708727396279082 245803549019149474 148268848944977098 280386811483329734) (.w4 319970281237843842 59044326418091310 65937534374184574 245802320700314774))) (.seq (.seq (.w4 183174778345559598 139690514076243142 185431405626199994 161893061793748126) (.w4 36805625655395582 159668559820820878 118996799913927458 254533503859893126)) (.seq (.w4 185568037126999118 245802320700445854 158686455330182706 199781389703388490) (.seq (.w4 187116080795555386 139690515066031415 202876691020713914 186128959799233830) (.w4 115342070637594434 136591399830882298 62423177272694330 183174778293129334)))))) (.seq (.seq (.seq (.seq (.w4 243131313762833606 70164683909303578 110691827794513194 144752138414525522) (.w4 13018503438868138 310117604780999042 161641229719113846 199921985407490534)) (.seq (.w4 43001013036324398 51300448792674502 14848554517332806 140808035348316446) (.w4 136593233779823638 118015803764801703 158125850432412415 239364873304869362))) (.seq (.seq (.w4 162063296029729489 37795134566630138 325882604236636846 239329040361129214) (.w4 139826227482395586 17946093645798142 216391939538620830 66079869355231178)) (.seq (.w4 111254777747932822 184444546689076298 182049488269022346 19070434458016586) (.w4 198375599433252878 200064440883025454 136308486037901778 144748921388466442)))) (.seq (.seq (.seq (.w4 13304075721834866 254489597500658774 58480066499650430 160061168144157990) (.w4 159108603479395174 268180225504385682 186130171153158658 252278551450033482)) (.seq (.w4 33849558637675678 245802320721807086 493163192717098 199782974456004774) (.w4 148272529736799794 161778148872618250 70128826401358210 316455288531914410))) (.seq (.seq (.w4 138424044072830850 248054146301628926 64956542324775562 140813524531743142) (.w4 199782974456011594 183034002202498250 148271881154662386 234684586343502934)) (.seq (.w4 25123520848138034 59325075518594006 185570429374503818 200206578476979362) (.seq (.w4 160517210939659822 183174713872946258 202881273675161143 39060603713552854) (.w4 183738428197896206 272120776459355686 24425073245359786 160515522892857354))))))) (.seq (.seq (.seq (.seq (.seq (.w4 62418109092140114 13018387581309046 52987666536928278 143623021481629486) (.w4 272156708134257018 319551925694826305 71850007784526338 245802320585491394)) (.seq (.w4 199782974456008490 143627131785122258 183170255709471098 26536178560172995) (.w4 37511413541441362 270709574674223518 81982050387304682 222862762822928330))) (.seq (.seq (.w4 141654058053865898 59182031686405270 312093702186796658 37929786303911378) (.w4 633325147324706 52989302945284098 143627544066332462 13300107126046986)) (.seq (.w4 181063076055158562 493163304524618 199782974456004774 183034002202629646) (.w4 208823476913115254 161892511964012933 31884267479565566 158127783167335018)))) (.seq (.seq (.seq (.w4 16540862024457810 187398062595834398 183034002202629646 50420239387267498) (.w4 53411446902555878 24418712291704854 233277332732314498 230887672994533810)) (.seq (.w4 185422673996482434 496749647959194 14713168720625830 70159426853734230) (.w4 59323314559583862 14148500776879762 266494248906854418 245803609167042062))) (.seq (.seq (.w4 55212602550849854 320671709585671458 55381771629168026 158118570315422394) (.w4 137996008605287106 69458814771073534 185423704854961270 182049484015867034)) (.seq (.w4 39060603711196970 184723474652266510 14713168720630886 196541674216425418) (.seq (.w4 155309404154566158 183170268578519882 63973862293019043 301957124063569098) (.w4 159675015145394574 272683833744365986 16540823206039978 199777042961990174)))))) (.seq (.seq (.seq (.seq (.w4 140816131540325582 74241041648649846 59323314560108166 14148500776879762) (.w4 266494248906854418 245803609167042062 259984587250929982 160093177326674234)) (.seq (.w4 19074227095541402 180919233315800426 187397680370226306 74243502781305298) (.w4 161922794702046854 276204971572565078 215961678033912530 160089702633505710))) (.seq (.seq (.w4 159106447422984590 239329040345276302 194992294948050074 180918219522376790) (.w4 14711296099554434 64950778360040158 199784125608300958 266494248906985458)) (.seq (.w4 58618957110382710 136591842224838098 128992279798287526 245802763161509398) (.seq (.w4 183034693655531426 334328949630082959 136590029828329914 58618957120214218) (.w4 196541699987016790 266494248906854418 245803609167042062 208788541700116798))))) (.seq (.seq (.seq (.w4 161891970911506550 31879774875878654 158690191958154822 143629867569323338) (.w4 256073653224539990 181768464380921474 19074098166830134 200203816687304718)) (.seq (.w4 183034002201318958 183176212815089782 254526292755914135 247770132919551666) (.w4 187257836120639314 280391522950776798 71668021141474 160090613166842926))) (.seq (.seq (.w4 138418478841665214 184442089970147302 148272611364377738 287356296770555978) (.w4 42574707550134049 204847737489260546 184442090080242958 199782532102427786)) (.seq (.w4 28613659631490610 183873766933996330 284258757789160606 57495548426129913) (.seq (.w4 52996222136946618 287179108008787970 181064446151164846 161782692984721874) (.w4 99159302873388118 16965178949043914 287215675363103174 0))))))))
def a19 : List (Nat × Nat) := [(1851,63474714011238188942224595363012272133),(593,427441512216710643369765116865383843987461),(1792,66635261154074427632883145179451064325),(2273,359221212863077842466735906855233561720674504833499196),(41,2377963828391714821),(1727,43847747816387130479338467714151258814810976043104),(1700,6004189991441577599614241099669509),(1736,344405969034954085987329208442225459150994),(938,302204142391316591692159897632731593687064),(1483,505114295044041993255926341637),(2145,120900256586213235449077905),(240,3310584006750838905522332742776100290631645788299491409925),(1893,505121248212255754184839905285),(1690,329426731582685350218523671892199667228702),(2041,1342618763083600430050557222446913217157219134302809473052),(2019,1272637119290351356740305649674),(2040,10247578089646237875777680750527911365243980179455424362627283664130403063746501166913217518213502487445082933568734593368069)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 19070460269240289 265503816678446286 259876645004971306 264378758511921282) (.w4 181772355386286054 39060603700188202 184723474652266510 144750437512320102)) (.seq (.w4 160518366245224838 140815358404531282 208788541726722014 181205106295508778) (.w4 158683384526708091 31596539094962610 58760167230866270 144757275195411538))) (.seq (.seq (.w4 143632496041984390 181626025896254058 4718874354586670 5840620835509670) (.w4 155309425651946518 266488596887310802 162206327050145910 195836821978190934)) (.seq (.w4 181626111738576998 194992423628379182 183034740919174230 265542046202532966) (.w4 119276862071839809 216526638257604222 82685140819314414 31884216004448670)))) (.seq (.seq (.seq (.w4 140813502867637086 17385248306566170 187255967758614542 266488596887310802) (.w4 162206327050145910 36139880173212758 137151214478102941 119276862011679598)) (.seq (.w4 60870976136611454 245802320585496586 5840620816895786 183034002190700862) (.w4 146723356606662622 117700489762248494 203298834663941022 206821841741743050))) (.seq (.seq (.w4 155304400495382434 161782641460844078 3590032317022610 181768009014378554) (.w4 39060603829551238 184723474652266510 320851879149114450 311524030480581889)) (.seq (.w4 284219359920719330 184442090082206642 181064446151169162 181200909990564950) (.seq (.w4 188661525930083795 326442350333727230 233281893921136418 183592790186067426) (.w4 184723582192260198 245802320700314774 160517206656749354 144753443975009362)))))) (.seq (.seq (.seq (.seq (.w4 254490310465229910 118434322389601598 133211625727923882 117768194568424666) (.w4 204844455883249541 57209791215504658 320812704801820566 161777852423541242)) (.seq (.w4 324048498595135546 159104832512266226 181626025988399078 4718874354586670) (.w4 493773244269086 183738428360949926 148272529736798526 319658789870965846))) (.seq (.seq (.w4 110838539774397438 25691555138342206 55241167349415946 184722272098655290) (.w4 181205187934753946 141518616394239927 2045549283709370 162060444057669390)) (.seq (.w4 209497434552603130 58478760836664590 324048485832270718 319547957173358578) (.w4 181768008997343734 15551636471880522 493773244269930 183738428360949926)))) (.seq (.seq (.seq (.w4 160517206656356670 148275076568912978 287321172571787338 113929258192380795) (.w4 65943074713175678 62423683949469666 287325334213824498 208788541726722014)) (.seq (.w4 187255396751445922 183174366012969426 39618923865216815 137152356877667750) (.w4 159103805878371438 271985296064715302 283660885431354222 108019958799344566))) (.seq (.seq (.w4 254529745866661210 58338671881293154 181766763394698558 17381172280892234) (.w4 266628565443084830 185004954089751650 493773244272498 183738428360949926)) (.seq (.w4 160517168001651006 330811281221554294 183174224279050030 105455894481801138) (.seq (.w4 160091828708903666 136586134281588754 148267122223940126 133776568594799726) (.w4 321696304102576590 97891266408550853 260014303016064346 196543838931846786))))))) (.seq (.seq (.seq (.seq (.seq (.w4 100282068512742938 133780777654227018 46096353057378814 161923323012777070) (.w4 244961649459138986 65938745376970398 140812171648370302 48766121810402122)) (.seq (.w4 5840620835509670 155309425651946518 187397680385168954 160374892878435854) (.w4 183035475498179694 203549923867299826 161919698029446398 97746014876505755))) (.seq (.seq (.w4 247770132863722338 90994261673707358 293512917618071194 181766763453554190) (.w4 19074098166830134 493773244269930 183738428360949926 187257325149294910)) (.seq (.w4 256076754315842002 143628192666035386 128463732650480130 73541335764770685) (.w4 58486152434091642 99995860291099522 187257325162138114 58302380505110030)))) (.seq (.seq (.seq (.w4 237918736439903870 158685437426472606 136593233740367570 198657061706076478) (.w4 160374892899406290 128463732530026286 74657320601121 125469087964274382)) (.seq (.w4 133350580806555326 321941288904495034 32304194954140466 185568037143780806) (.w4 245803579122062494 39060603713556266 184723474652266510 199782974456009830))) (.seq (.seq (.w4 143627501119934930 256077450099097870 9540550635496634 247778074303602557) (.w4 9504623123570366 272965308734579366 155307986894786466 198656679453595194)) (.seq (.w4 160374892899406290 273001133070948142 43282981870050637 39768672155016166) (.seq (.w4 181064390180674970 39060603825362058 160516712721093654 58761717637256278) (.w4 264519873144260226 140534287285558614 263673980163925398 146719233324687594)))))) (.seq (.seq (.seq (.seq (.w4 136591344022915586 180919233315802994 198515941950297218 135610665589477838) (.w4 159108027952995862 112803113502705402 58761674624142818 58197092538582658)) (.seq (.w4 198652869814584946 183174580761334226 264100100020476746 251291735448554274) (.w4 160374613706872474 183039199165224022 331929879683702099 264098189976870362))) (.seq (.seq (.w4 136591288158330230 48766933469037086 181064390180674970 180919233315804298) (.w4 135605464316712066 58196869286010390 125048245652227698 62423074062009990)) (.seq (.w4 155309404154566158 272964131941718858 497106151739378 146686635632427174) (.seq (.w4 241867683958563766 203577994572141058 90988738431619578 123642726186945038) (.w4 58618957147605054 62847562988196266 140812240367847150 39060603741215562))))) (.seq (.seq (.seq (.w4 184723474652266510 160517167960233062 256077450111815798 273001128836670650) (.w4 130819474833611841 267754856261029182 96197133553306562 44970573335432922)) (.seq (.w4 89443499396373210 155311319691626974 330811281221686474 148271838192800850) (.w4 244639652609987670 128989887486168794 126315888265862210 58479903256677694))) (.seq (.seq (.w4 187397680297745850 286335244487068450 96337737931362814 100278937449860018) (.w4 245802320569242114 148272529736798526 140391234671022542 50743073701661863)) (.seq (.w4 162060959711560934 185708778971927682 353473831572562 24840190364943030) (.seq (.w4 134477605831607895 136595664655812182 183039199165223374 292067215562969594) (.w4 240486985047939762 0 0 0))))))))
def a20 : List (Nat × Nat) := [(1886,10669052583650393411626055699349509),(836,347128228294874816625886385516650555392096),(2271,737774213228861544608959296907654078808203),(1483,61659459844243407379873797),(1446,61149356089528325757963010986618511405),(436,181104261138424578621246215772022005107298878559076368),(1939,505126083915457643261334781957),(631,18481038157802846073948376082674724630597671504335203087925253),(809,1240241476963626446451639733788330989232478929863091389948945634566149),(405,2746501411849730352551789307413294214197527218037767544837),(1708,752744809664613648361788029262906728398990)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 17523559133416393 331930747245762766 140388357012394490 185005057125590206) (.w4 136591288157671330 45670678641181166 160516824362845546 13867059989385290)) (.seq (.w4 159106851062353678 256071986767396922 181766608876020922 39060603950006406) (.w4 184723474652266510 208788958261482578 88916438209466486 119841804827171905))) (.seq (.seq (.w4 315043382654995414 280816089081386510 60171080974403638 61153735375002462) (.w4 105631488763528907 59324087681485046 196541691397211782 106612047141996234)) (.seq (.w4 198657022941798394 198548111177354074 119840486137208825 88459569719746070) (.w4 102248497709779738 3592944155955626 13862769441181714 140816187314995582)))) (.seq (.seq (.seq (.w4 245803570531996698 39060603700186922 184723474652266510 160517167960233062) (.w4 256077450111815798 273001128836670650 88913070850776601 58196998052192489)) (.seq (.w4 196549426632263766 312126627332429370 110840571102168913 144758030930353498) (.w4 146719241792065522 160378182928107998 140812382042006714 160515845092875082))) (.seq (.seq (.w4 161747084484613206 146719203136315590 110800066455475282 71426287778727550) (.w4 279334826905771778 162063540843908665 31600438978748194 114354159459959746)) (.seq (.w4 279162315252242874 55381831643366594 24422809690243082 159392324741300910) (.seq (.w4 118575184497019122 58196753235773270 110693425531651718 185708774675516498) (.w4 194995958610988962 180918219522376790 199782974482486402 200064440872670410)))))) (.seq (.seq (.seq (.seq (.w4 146722991413334482 12600388232089442 161786755864793106 200099114107212882) (.w4 55668795553022641 118292107605247846 136309156009543734 161781206926041290)) (.seq (.w4 130958493315732566 136313669961582542 159106464483149775 243976955184613798) (.w4 24136481452008494 66645452278400214 254525893127380722 58197019566476602))) (.seq (.seq (.w4 200066407898879182 184442089921126146 136593233740371082 5840620835509670) (.w4 155309425651946518 199923664739833402 10911632978022866 12318947616690162)) (.seq (.w4 148272529737982154 233243309115380822 55663710311744178 70159710494073406) (.w4 58759677411790122 196541691396163194 143627024426802714 295338003724697910)))) (.seq (.seq (.seq (.w4 136593233740370422 198657018756403518 183034693655533106 161817452121231142) (.w4 330949153859244537 185003622763534142 125048494679327214 12882374499045790)) (.seq (.w4 58197092763371554 12459685278058098 199919382527149962 194996035750667234) (.w4 180918219522376790 199782974482486402 12741125837492006 58618957110383094))) (.seq (.seq (.w4 183034002201318866 146726332941406526 161893160615612534 2189099794106906) (.w4 136449240683847254 39907591902171122 140389783076934138 323213741839161022)) (.seq (.w4 158689856927631850 66078190077024194 270996031804606086 19070460227820362) (.seq (.w4 183874733522879594 194996035863778330 180918219522376790 200203816852984962) (.w4 183034002201318958 12741125720576074 148271881059242446 211006777365304406))))))) (.seq (.seq (.seq (.seq (.seq (.w4 65938809759532670 288590962336801634 318811659101997546 110830774473523886) (.w4 204845198893065262 141656351662212946 90995099255773190 159103797391725050)) (.seq (.w4 199778722553861646 12877817473208782 148271421636411754 140813485798789586) (.w4 266628385144642378 185004954089751650 39060603825362006 184723474652266510))) (.seq (.seq (.w4 155344532713706578 159952994048610793 71433679432786162 19074098108370082) (.w4 61015411366494222 18652554701017406 53136611706471902 56224633168134834)) (.seq (.w4 46237189156574862 114494806792537070 108158613270237058 253683014472900362) (.w4 70448516944303374 108441617181385494 58196744663533626 65796792347723414)))) (.seq (.seq (.seq (.w4 185708774565676894 182049492563989666 187533336868363082 12178266007998766) (.w4 161077416246185998 266628385027726310 185004954089751650 138566152844940374)) (.seq (.w4 39060603697827698 184723474652266510 155309528729588838 55663302312234351) (.w4 204844395961194222 159956112202076590 161361610177713486 269028765106377114))) (.seq (.seq (.w4 74101927694896206 245802320700443010 187679163783515946 144608140936286510) (.w4 11055561650012514 183874733522879594 256077450134754330 2185676773729466)) (.seq (.w4 5840620835509670 183034710857946134 209033338652923078 204844490204448034) (.seq (.w4 98453881315594678 183034629253829058 98486587331772478 55663289404949989) (.w4 329819367095209914 269591191188866306 158548990575577882 185427269594455566)))))) (.seq (.seq (.seq (.seq (.w4 45669897070515358 90990950336632022 124907697318204594 157981062733434710) (.w4 110128946619031882 39758677849346530 181064390180674970 2185676815275146)) (.seq (.w4 12178265962778638 158967221800737902 39060603840435398 183738376824886294) (.w4 5840620815319630 59042693245275946 114493655550594050 308147712619815154))) (.seq (.seq (.w4 161358534783469626 186412496479259162 161077416347246778 12174130034187238) (.w4 266628385144635454 185004954089751650 39060603825362006 184723474652266510)) (.seq (.w4 187115341990794342 138566152844939582 74107690488927314 140809869522437758) (.seq (.w4 62422799256722250 155309528697079774 138417631850632274 139126676092555142) (.w4 327571371652777246 154745092579068858 116182916889808738 105345233477503666))))) (.seq (.seq (.seq (.w4 270572680143015778 14994824046642026 101967435050718910 196268424066567090) (.w4 271557169376205798 110699653250096698 79731032127113338 59322627390768826)) (.seq (.w4 74382036849854094 99999734465109806 158545065059879426 141372557506184534) (.w4 140813528776774810 48766753062722378 181064390180674970 187536948979242122))) (.seq (.seq (.w4 70865468026983638 138566152844936302 308152614316475678 148128111439185606) (.w4 155309528707173742 5840620835509670 183738376824886294 261705549653771871)) (.seq (.w4 102389621788182858 137149900197794938 138138047476571951 126032974210865962) (.seq (.w4 130397472921157638 140396014884818550 190912136217036322 280850722612123326) (.w4 196299459669857738 0 0 0))))))))
def a21 : List (Nat × Nat) := [(2238,181107914981748113914883824962348796430818525811163200),(434,96684391408090000673430666178665017439944206703688101402738147338),(631,73147428407473257655263378),(1042,7526974206839500300293),(1984,599223733440224942117709029515),(499,2488937401643290960389064474614557097176407256768112017432),(1411,22107453752249426376975289416138237448485976801290),(1103,918797549123674117),(646,344405802536611559649135838415864871354444),(859,3914935900467133377980630873399301),(2189,545844987351280958889806890449264542203909),(1785,20791808587641129477484623992097579902749085198695449864945678),(2327,335271766524950334564957974943181388946788538762354735),(748,210647083007735205645883116241378735217866823185134459493897207838),(407,32071154926339131849786414446711939077),(1394,8131949425875649848817894049166641517621278130266751855715181610605508977706050130595085209649826106866831443023921629348221717101186351253377530008631400600199847382389743621)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137154774996163557 312514016251419338 126738147751830294 60590063669677718) (.w4 59041186747975302 74382036849854526 161364586444557090 161075273088829022)) (.seq (.w4 136306420275158190 140813524481676410 39758974095268682 39485002344629522) (.w4 183175486997599338 493773244272498 183738428360949926 185989313352897746))) (.seq (.seq (.w4 330811281220241094 120968391752617826 308185500875691206 135744071385679685) (.w4 204847698774754911 116184601407464094 271279680034637446 96197292467489734)) (.seq (.w4 71709978843483866 106295208323908718 57353749939555634 241862194923768486) (.w4 161358539122217446 161075273295660318 194993278449687370 183738428360950870)))) (.seq (.seq (.seq (.w4 62418938098029778 256072261776642162 271980077606053050 187110669010010654) (.w4 211003689285521726 247772533749648374 140675003332757330 271980077543787250)) (.seq (.w4 181063076056207770 245803613482062894 493974943895338 185989313352761510) (.w4 187115011279619782 108124585297776958 76359732054269330 58478202435603466))) (.seq (.seq (.w4 121669570936637274 61015424348527790 31183723036116718 204844464664418010) (.w4 67628630312948150 211038189584191290 292531178227700162 59041216829661974)) (.seq (.w4 65796796642690678 185568024302782290 181063076056994974 45673483465987158) (.seq (.w4 185989313352762730 137289821604745330 187115406401406062 493773244272958) (.w4 183034740919173286 14989153506137190 128706770668979154 67632710494653050)))))) (.seq (.seq (.seq (.seq (.w4 323350553543905718 206958662221108558 119276861971177018 136593233777856418) (.w4 39060603825357390 184723474652266510 185989313352897638 148128399251149222)) (.seq (.w4 323385149618066630 99578063015449005 68755131505377706 76494056954988418) (.w4 136587925330790014 158963171338944982 155309528697081698 315467939131397202))) (.seq (.seq (.w4 34416606010213098 493214732321194 155309528707170470 247914872157082706) (.w4 58478219663706242 159534290407459450 272264709403640554 59041998499023090)) (.seq (.w4 188527733569822842 212304500732006794 161075462061622878 140810865808055470) (.w4 139123175733924950 5840620835509670 187538310485316630 61013843871207726)))) (.seq (.seq (.seq (.w4 120968391752618406 308149203974688782 187114719471803502 69843988465127742) (.w4 202031080674500798 106892272255568150 58196744646363422 65796792347723414)) (.seq (.w4 59604076579063646 25125818541085066 5982127171641002 633329518969522) (.w4 56085592211783686 46238460668347950 101546966384579010 98590834788207454))) (.seq (.seq (.w4 308149203974688782 256075551724865262 185849516416640186 139119589334522698) (.w4 5840620835509670 187538310485316630 155309528707172038 211846153344082)) (.seq (.w4 326724997682496530 161221014196132366 132649139521524202 272265005704089290) (.seq (.w4 82122787731088150 59322627366914966 66359733914240638 109988166128961362) (.w4 13018503438077966 136593233740366210 61013843871207726 160234481806672830))))))) (.seq (.seq (.seq (.seq (.seq (.w4 89862791303337158 36662117886496091 181062998668025742 144580894771449926) (.w4 109988166306824590 136591318262286150 159921306727945414 273109568068853306)) (.seq (.w4 89864556500944862 61013869696716706 160234481806672830 183034813903079150) (.w4 277605664432491867 137151631170673190 247770132908808046 181063076056205138))) (.seq (.seq (.w4 245803613482062894 5840620816895786 158546456575677650 155309528697079814) (.w4 276204971375170642 633329440588506 207378400688014074 161074482965845642)) (.seq (.w4 139263101347109998 103096461612488922 120265022388900290 185568015679031022) (.w4 19074098106406050 61013843743409398 159533225314943934 493085980561866)))) (.seq (.seq (.seq (.w4 155309528707170470 316032469443646546 65937521246144118 61013843871209690) (.w4 260154842981763955 112663544257252226 58478236795341902 187534715487455066)) (.seq (.w4 138278866555668487 74101596959869954 203054601394132014 99431583173251561) (.w4 19075485381627738 187115329054507022 226905719799615806 58198329531499982))) (.seq (.seq (.w4 191615793620518966 118433759936714282 203015611608402914 186549746559947234) (.w4 331371297629342578 245803549019148698 194996035709243178 183738428360950870)) (.seq (.w4 61015377145435346 159533225314943934 493085980561866 114211828465336486) (.seq (.w4 183033843276779590 59324036156786695 329543965133967190 137152038986518334) (.w4 12320730166267918 136445061543690606 17386605459606874 180919233315799630)))))) (.seq (.seq (.seq (.seq (.w4 33708490500543618 160234499060208010 5840620814536046 183033843276779942) (.w4 85078054869505054 320395818065659886 80722594216872962 74101927704856862)) (.seq (.w4 65796560420275830 59612383045814110 109989089543132326 277611525908171950) (.w4 148134515166349278 109988166203015518 136593233779822498 157979692673601838))) (.seq (.seq (.w4 59643096469803078 62419238860168785 256072253189987898 245802320663873182) (.w4 157980573072297770 292489505337316550 66224558206027770 144611125860180502)) (.seq (.w4 12033452688740466 245803609148686722 61015424420220714 273109568114434583) (.seq (.w4 99150168410488894 59607207741294570 140813502961879546 20759310088084298) (.w4 184723474683205030 146579122823566438 238625232719258134 5840620814537142))))) (.seq (.seq (.seq (.w4 187114182442029478 206781298346889534 89726589258764090 61015377169942254) (.w4 316028042348530766 202979251453363830 12882391582051502 58204595802542194)) (.seq (.w4 140809869352961662 493163304524618 146579956134510758 183033843276779930) (.w4 191618035594592823 199641914922437326 108723431434947658 59041186747981026))) (.seq (.seq (.w4 74522757189143846 203022681082103874 223847890992956978 137152039025582410) (.w4 12320730166267918 245802320529391982 194996035710816042 183738428360950870)) (.seq (.w4 135746983492785362 71284145621239494 19074768261419458 120269553354477638) (.seq (.w4 16541523449418122 160234481663541262 183033843276778862 75790683100452491) (.w4 311841420092580510 0 0 0))))))))
def a22 : List (Nat × Nat) := [(407,990410368334820782753558151308),(1835,181107915026349604311640802910995316842602112301498398),(244,6125718536684112783295105754021929),(859,477897448787491867429276229637),(1934,272257300057292796696303889926701006946309),(1940,544485852111016087815415452008796161056773),(732,22107531821190344220845786264376324317265525825546),(396,3833838456654461481393124853161989),(854,31739010228759693430581744861169590277),(423,18727430128633958789950724607468763571673102516229),(2181,34065321468280725028672971305660948485),(638,30243466471748953781630809790545666053),(141,545841498066944794674685583245632973537285),(1442,30243466402422497307453824830370209797),(2215,4556207876392784708266520210298712665459878915022623997344852694167563347686345399879682336227358)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 58761910866354845 141094256311469686 272821895430867006 208221563071567622) (.w4 188522781480519218 90850298778946614 148128111566330074 159950330935318154)) (.seq (.w4 146580836606354634 238625232719258134 245802320699396534 44684734536290090) (.w4 187532881475077482 160234481714925330 183033843276778862 144608196872801627))) (.seq (.seq (.w4 267903466619604174 136593233740367994 267934579199380326 211039151686751957) (.w4 76493163585275526 161077416432968682 31881226574824702 73966799493079190)) (.seq (.w4 62425251610035874 181627254329118834 136593233778775086 187532881475076638) (.w4 158542642673815854 187114964043235894 217483854337347902 356119402316858)))) (.seq (.seq (.seq (.w4 161356357203338158 99432738625881106 184445332807552858 44684657338684546) (.w4 160231492366303246 71289123601585350 91558537879719734 31877996892983726)) (.seq (.w4 140391432323403610 316029644538846434 58479744365169738 74100089413109366) (.w4 260718467137865782 137152859272055982 250442964121096206 2181824070484278))) (.seq (.seq (.w4 245802320663880102 194992423638470442 183738428360950870 120264390864213202) (.w4 158967831686615490 493163289973194 183033843276775590 273812777885471774)) (.seq (.w4 249181459307240446 211038322757405310 59324263803456590 58196946501699214) (.seq (.w4 248052157612492938 323489302526369214 62419264467044226 148130619765492790) (.w4 12033452547576286 331371297845215618 245803549019148698 194996035709243178)))))) (.seq (.seq (.seq (.seq (.w4 180918219522376790 154746591661724802 158964855092090022 155309528671785418) (.w4 205661905257043026 58764341792148474 185986925247661694 14006736758152075)) (.seq (.w4 248059695343277990 267895585108985678 181063075960915958 187536871728157738) (.w4 62418938127126830 82724044560076914 290137829226645569 146586402838743006))) (.seq (.seq (.w4 144608196646474206 62418938127126314 245698056075546738 58479804635486409) (.w4 290132589318833782 140812330561506478 135747030689848138 139969017948606578)) (.seq (.w4 249185379410086966 108123764859669578 82967328704892050 76639132344063170) (.w4 161217612676109507 94787546858981994 36672052158338410 41729818543461598)))) (.seq (.seq (.seq (.w4 60449635375055538 137148688845307906 55381994871920250 56934595481241146) (.w4 110974904970320222 249179243049584142 316455606479818630 334467462327243970)) (.seq (.w4 128292277609236282 58196959433002326 109990171826784246 185708778970222474) (.w4 183175366701028514 194996035818691402 180918219522376790 154746591661724802))) (.seq (.seq (.w4 137854231838790822 245659349782693614 148131096391258562 136063552617125062) (.w4 69039084812177893 237780902477891502 247496947364336046 263255220888995686)) (.seq (.w4 126175073241729074 181626025906212182 16540823376434230 493773244272498) (.seq (.w4 183738428360949926 146582236792820946 137013530663523526 161084425665940823) (.w4 205835386572833630 204849584138034994 58480612155658118 316455606479820330))))))) (.seq (.seq (.seq (.seq (.seq (.w4 316028768339564282 76353349563518266 277608361589671598 14711540797087290) (.w4 184440629814034818 185849520755381386 245803613481144226 45669948493467434)) (.seq (.w4 39060603825358186 184723474652266510 61015377145435238 67626268100595534) (.w4 159953006712396614 120968761343936814 183033843276779634 118402910186835290))) (.seq (.seq (.w4 268042485920763530 187536081436611854 57497196479745078 330103079769804694) (.w4 67626139184991238 53840337910695094 633342319985866 109987251268027194)) (.seq (.w4 13581453391495982 70867027022909510 159949171504385822 183596574070737198) (.w4 185849520754332778 245803613481799586 61013843842109226 187114182442029478)))) (.seq (.seq (.seq (.w4 303081851393216830 29063985732421935 73966421401601042 71429976972396150) (.w4 136593233740369694 114214057579581742 161075217515579267 27092711889895434)) (.seq (.w4 159245587158077930 290139203766783834 136588341710358734 187115380732794070) (.w4 79344940317348946 10486151960140537 29063453165159466 24427761787535370))) (.seq (.seq (.w4 36662942525620910 40603978734178734 181064390180674970 194996035862074506) (.w4 180918219522376790 10907548508165250 183033843276779978 37938722842447670)) (.seq (.w4 48204211126468614 161356456018384278 313075458567245190 60025777975141054) (.seq (.w4 79307350713246486 114211828445939586 137155818617897390 19778090472247310) (.w4 12877856004316978 137291943185940822 185003098621026726 245803613481144226)))))) (.seq (.seq (.seq (.seq (.w4 48766173238985146 5840620835509670 154746475698525206 160234481714925330) (.w4 183033843276778862 236234163222320158 183034659315450310 137047310478279126)) (.seq (.w4 121674574605786001 61013843845646858 187114964126862394 257764088144235019) (.w4 74102284140350758 159916586607118390 90432188140816362 133212321270925158))) (.seq (.seq (.w4 203296708681076006 185989442139129122 493773244272498 183738428360949926) (.w4 144612066628800298 12037528569184606 183034813877785034 71284058701009214)) (.seq (.w4 59575494758305566 331367011333246774 185849520731521842 46095219109986846) (.w4 155309528707173722 5840620835509670 183738376824886294 19923505177200287)))) (.seq (.seq (.seq (.w4 138276401320107250 71255909802038 144610528835732142 12033431074181190) (.w4 110130776311662278 203296708681076006 187115342045971746 194996035836122278)) (.seq (.w4 180918219522376790 136591339699115138 136973094606674762 157982669268648490) (.w4 62425513757320358 160937383131025522 182049488269022346 19074098166830166))) (.seq (.seq (.w4 203297163924014354 46096443129005346 39060603843841370 184723474652266510) (.w4 155309528729588838 299845400238784823 158550910331191850 183175396803941514)) (.seq (.w4 110128946548900382 158966663189828066 5840620835509670 144613376536941590) (.seq (.w4 13585640900723086 160229963364503666 183033843276778862 113795891012600363) (.w4 247770132862667766 121677632590382926 148128369068147242 58167366))))))))
def a23 : List (Nat × Nat) := [(1762,564908942393945260383484603873765362851850),(509,732327867324799169790880263611312185131038),(854,430846962360986192897242308613),(973,158977877809389800436056069),(841,68626567896081038211335667898219905158),(77,430846962360986185200660914181),(443,3673304922491450479310395070732589892590129738199958245515211612731656124267753504773)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 10907569823876845 140527788874599482 158966684770962778 136593233779822498) (.w4 5840620835509670 187538310485316630 183033843276779822 80856342536359698)) (.seq (.w4 263114590782170386 88175865711763502 59323464940456146 220045075297535614) (.w4 187676801647060134 88596158160637714 51158379046078758 146584397194134198))) (.seq (.seq (.w4 315467342971473754 136167224642707666 316034875801933134 119276861875620298) (.w4 58478236794554754 230459649435830094 245803549019149474 183034813909243094)) (.seq (.w4 88596158089465618 234825379692120358 9929434096411282 24137224429830154) (.w4 136168379868054186 85645202261483726 185849520755250282 182049492602131482)))) (.seq (.seq (.seq (.w4 183034813909244746 234825379557247446 185708727396147858 234861269466551458) (.w4 12178682792841329 55521674899194242 295482576799734290 30757421796791458)) (.seq (.w4 138423306331825594 100003024537458366 148126599493784010 226947487175084098) (.w4 58196744638762058 295480966074534282 185708778971009454 45676816302281890))) (.seq (.seq (.w4 161078198093284714 139264041986499750 189365522606392998 246787659310633410) (.w4 289856109506008674 194996035791161790 183738428360950870 187816791752247422)) (.seq (.w4 137435803241355050 82401977673646574 109994162015897330 230463390347367658) (.seq (.w4 187114182375313194 144581470297067838 74384283319599458 58196753276804646) (.w4 291125121911818634 189368443352584262 107039705600693802 85640546294368702)))))) (.seq (.seq (.seq (.seq (.w4 109992100433304686 82408166935696618 140813502961879510 139119537794915146) (.w4 5840620835509670 187538310485316630 185990176640799022 62562007754147526)) (.seq (.w4 44970550717549934 293932789348245630 58759922245506774 247918012898805390) (.w4 187540204524999942 62564108021731630 187115011316715330 58482865817752658))) (.seq (.seq (.w4 107034152064321530 189368383205087582 245803549019150054 61014423693366482) (.w4 102254514869440322 185990301191049330 68757493789267207 71851403466441982)) (.seq (.w4 76781227048378530 88033074990221134 102254514987534778 13163845119447054) (.w4 183033400733532506 185990314079751978 12210886284611346 285350173344468317)))) (.seq (.seq (.seq (.w4 161357723264818630 280139802606901858 76353349754754374 108441617176792682) (.w4 58767550161028786 137155500717311606 206815751391610710 12033340930330738)) (.seq (.w4 12178704312765494 245803549019148066 39060603825360682 187538310485316630) (.w4 62559675568689454 87754662578425750 137435743128589510 17386725564157294))) (.seq (.seq (.w4 316207481738166286 58482128081718273 114210458284130870 183174752664620086) (.w4 62559675568688938 87754662578425750 185000010523807554 146578272363676142)) (.seq (.w4 183033843276784410 112667820972676126 289991379369793238 260860978449549442) (.seq (.w4 139824015572798334 44407601793012198 161080611732129086 273105346126221706) (.w4 70861933185408178 140808250226966598 136593233778775082 39758845133520982))))))) (.seq (.seq (.seq (.seq (.seq (.w4 181064390180674970 39060603825362006 154746475698525206 330946113037340434) (.w4 120968065358696858 493111809999390 187120139548950694 181203195067437374)) (.seq (.w4 211997464626495 55665900747161894 56789262518125670 191900446643127574) (.w4 137151227247793854 60590733640671734 59041186775764294 296748054430681158))) (.seq (.seq (.w4 139264660359549418 185564365059596450 180922338568639646 187677686424212506) (.w4 135746893297946926 65128181977384646 60029463091290261 74100128306897446)) (.seq (.w4 65937521246144118 182049488269018938 266628385020255050 183175366741132386) (.w4 184723474683205030 62559675586384998 137432835438748862 17386725564157294)))) (.seq (.seq (.seq (.w4 316171240804122638 187111931879165282 39517579796615486 28640815518909241) (.w4 159245535401804458 296047467942581950 226941349780724778 58196744686995914)) (.seq (.w4 65796792347723414 185708774565676894 182049492563989666 159952878007032650) (.w4 127691013189342406 58761283794836522 105063767118907006 161217853164818138))) (.seq (.seq (.w4 214837131186868110 57355442241996030 12459681009705122 71285717685836666) (.w4 160230835357681630 316171240910947646 245803579121930146 139119511912386346)) (.seq (.w4 184723474683205030 62559675615482982 187113168828179646 120968065447432510) (.seq (.w4 493111809999390 108412700292219046 109993620887375498 70865845851984350) (.w4 185990301147794614 238379822527745810 108163659787996169 13586079023828138)))))) (.seq (.seq (.seq (.seq (.w4 183034805397164102 185990301147796566 211006382116376338 118291643575771926) (.w4 114071919968065818 160937731205827638 140808271575974154 154745036941366298)) (.seq (.w4 186830877786444966 157984386987790822 181622203331840482 161361086108079234) (.w4 160232364389238014 330948488391887338 183034813846851994 17386725564157762))) (.seq (.seq (.w4 120965780359806990 265048018683629886 206110062630863930 36666996972126902) (.w4 300549126240145838 245800285015705642 47503792314847018 181622203331844058)) (.seq (.w4 114495502485755010 330945576259883078 17386725564158362 187116076378816526) (.w4 265046137487954238 206110062630863930 159245586938266294 16537129644135554)))) (.seq (.seq (.seq (.w4 187115380594114574 27132680821346622 73967185944060693 223421589825193830) (.w4 181063076076523322 61014423645789002 44407597635142982 16539371595700186)) (.seq (.w4 180923678594499002 140388369940419638 135745780833781490 89584326970118634) (.w4 87754662578430746 185000010523807554 183029281847706094 47539616607048902))) (.seq (.seq (.w4 159953015333397265 140809306678952826 61014423645789002 160232308552304370) (.w4 146581785940920810 183033843276779282 14006736758146375 59885250981336998)) (.seq (.w4 135741915325597310 44407601906259134 161078876565346266 89300670191047114) (.seq (.w4 158550880378626842 120968065335232958 180923687187318470 136591318223361066) (.w4 19070460116009402 56852494 0 0))))))))
def a24 : List (Nat × Nat) := [(1637,4219248805872542356338931108044805),(608,3322626947490831354375958823364035495040961742611469910021),(2099,39097800558790884412272623416514864482601320808453),(86,18819119646606090576786497566333272937868877340677),(1612,20138278856648950237429102967304702869477820627752844288802821),(192,261366768021619074159525712113138237972485),(433,720071553928938742514587151411177912016901)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 155309528615944357 160899996673053862 13757508258964666 110558941554871297) (.w4 140668921404132370 296746375098468406 185005057129385142 154748369777659810)) (.seq (.w4 114529415549490374 133352315997854045 29071957362677394 206533000748400862) (.w4 259880502072250806 138136574492220106 137155500812868490 161364487595557394))) (.seq (.seq (.w4 183877718585052342 140813528776774794 136593233778775066 139120400973890030) (.w4 144613445228500178 13444903412367750 3588868378135386 4720252979314806)) (.seq (.w4 5840620835509670 160235237744382998 330811281084059762 155309528615948270) (.w4 88146952940622930 136869481692071574 68473609377620446 105625810955734866)))) (.seq (.seq (.seq (.w4 88456563236609986 102255885053397286 3590968470999462 13440556977426502) (.w4 330808356437950826 181768009034829730 16536798890367818 493773244272498)) (.seq (.w4 183738428360949926 13726318366757166 155309528615948270 202178921051821138) (.w4 187538413666768198 7961333942362291 185849520753804094 60597133278872383))) (.seq (.seq (.w4 74382019656091254 102813616727459882 241302354716594014 140812708341816202) (.w4 154745036941366298 146581579625990110 103761229237523654 58478202477545462)) (.seq (.w4 73545179652099366 248054038990232266 138421519710492402 245803549019149450) (.seq (.w4 187533336757341994 70865553955426606 137434630693785714 3590032316241342) (.w4 160938156291719226 330803850791158162 181625974310506510 61014079925589038)))))) (.seq (.seq (.seq (.seq (.w4 5840620835509670 183034710857946134 249146847138878662 248051599265827914) (.w4 203156808689059894 181063075914915386 187533336868363082 114212992319426862)) (.seq (.w4 2040803285209158 14149029022468390 144617864617460090 187114869617131910) (.w4 181764328248381758 493773244268678 183034740919173286 204814538354791526))) (.seq (.seq (.w4 264944521724494794 161080362731117046 2040803285206134 140813502981671206) (.w4 245803570531996698 20759309965266730 493773244272498 183738428360949926)) (.seq (.w4 148126625387975846 14149028981178726 143491964711276614 183033843276777158) (.w4 316032452228518942 73959351923705530 276204971364288578 24136481405600466)))) (.seq (.seq (.seq (.w4 299283128777245414 323489985361544890 40190682733550474 2050806084997570) (.w4 140813528776643722 182049488307033114 4718874354586710 39060603738325534)) (.seq (.w4 184723474652266510 13726318337660006 114208856337876958 13304165871194590) (.w4 187112352770368698 82405989343105342 259872783861450003 223420765142589326))) (.seq (.seq (.w4 36668427193487162 73678319336755034 245803549019149450 493163193503530) (.w4 13726318337654950 114208856337876958 13304165871194590 82403661434004666)) (.seq (.w4 155309528601661862 159915134902277202 137151218773066582 45674166202861242) (.seq (.w4 13304213239171366 181063076191994214 5840620816898890 187112352770363694) (.w4 160908230127063358 146578504303845574 161356503429972351 140389357746852250))))))) (.seq (.seq (.seq (.seq (.seq (.w4 295338845676831262 135600679589319134 181622138949018810 61014079925589038) (.w4 39060603840435398 184723474652266510 206500789738476626 73542512431007598)) (.seq (.w4 74667437357860910 204846667770700846 133915785458029034 121535421967568826) (.w4 12600525719802278 160938233799445678 195696699658667126 186553225207549814))) (.seq (.seq (.w4 136306128238481166 185986452863517054 181064450445743226 136591322518066218) (.w4 139119640763105414 5840620835509670 183738376824886294 186025305148691654)) (.seq (.w4 160935489272357017 13440814550683762 226804460624482286 66500277943340106) (.w4 108863752319469174 245803613443656706 187115213259607850 14151931299730514)))) (.seq (.seq (.seq (.w4 183032464520318958 17948867074823366 110130385451158914 19075515446662190) (.w4 155309528564563982 290697694316434598 187114659046949246 144608145232658943)) (.seq (.w4 143486037914748798 183034813799268862 46098749573988703 336297049673895010) (.w4 148130619879790886 13581534858121694 17948408495935558 65935524054631442))) (.seq (.seq (.w4 74383153583031790 205971116127880830 161361872195356258 331511992215080314) (.w4 245802320658109678 187115213259738922 109991257501832274 146578504304103406)) (.seq (.w4 33291259128288454 24136481665131154 264947193232819218 185849520754857066) (.seq (.w4 158544940435313690 14007793182249074 224305902007162054 251009496119054785) (.w4 158964404108990778 138419587025278654 209637450545957334 71148807058823690)))))) (.seq (.seq (.seq (.seq (.w4 76357008955610438 58902326221414654 73959351923705690 12882000846456898) (.w4 185568024233450606 245802320700445854 187679163895320362 158544081490219310)) (.seq (.w4 293616290007422150 226804460638504934 58196748949851210 110727488922650254) (.w4 36671618383413933 110698120138133954 148131117790992170 12596436855361550))) (.seq (.seq (.w4 158543484447818118 185849520754857066 181768009034829730 17381223820499786) (.w4 136308507486393554 161078339753284846 39060603870055810 48771146966963222)) (.seq (.w4 185984769103168030 207344209645605182 61714851105410986 51440657981842470) (.w4 633342584620194 24137233042833410 110696853131953170 144612289921089594)))) (.seq (.seq (.seq (.w4 143482288149299302 185005031358270518 181768009034829730 17381223820499786) (.w4 138560779777017078 108162513036709750 180919233315803030 185986079238853762)) (.seq (.w4 236792196550170358 88594427161281054 187116076486693346 239996853130563902) (.w4 66362594160216522 284227692246533038 157977832884865506 331367243136307622))) (.seq (.seq (.w4 290280241784488978 136308485994648602 194996074446918894 183738428360950870) (.w4 206817924756997482 19077155996504554 161076759110025230 14148496312569218)) (.seq (.w4 14007793182249074 155309528688827502 86205475165672530 120407318833205146) (.seq (.w4 71148807058823690 226804460584898130 120826911453546618 59041152395708042) (.w4 148128923130071094 256072291718729710 44969813125435254 88632137194215158))))))))
def a25 : List (Nat × Nat) := [(97,7379215583025601650705),(813,18280471306568889565690814129984751089724383914199418741063685),(207,10506748723145084416988137170108426),(430,562186683458577752675962123996843371225098),(95,7379400254252441149457),(1321,626063573344591877),(768,321263112362498808727504538642870664699909),(782,72845492294105368260517893),(864,40047456003303486556744503084135489541),(127,8356897512285900537777613491675153),(87,560836520426216699553154175275792391741445),(997,275397698297977147239058339690707103119747292107907077),(1339,63173937942559363915325473),(1593,37636990271787878749095775325988165032423077453829),(786,562186683864329931712332406920274179604510),(629,20507494964559293468177580569329904197601794305134757098555165398160437479161316572935044961950507013)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 140388945399321837 140813502947332578 48766121810402122 493773244272498) (.w4 183738428360949926 187115213259740370 48806400056955198 58204020358584621)) (.seq (.w4 187534973192570510 33574563654767830 24140527259686590 244677004770217598) (.seq (.w4 141380490327040350 136308425906524066 326415104116068466 183593352836489878) (.w4 184723582192260198 158933468587168918 325881878418885022 184438198796746754)))) (.seq (.seq (.w4 181205106327884938 40180615205783107 133211191826780582 203298834735767726) (.seq (.w4 160943001088362050 130677096682295410 324048498692525570 58196744596554086) (.w4 234123733489881070 192464397467194842 297173204763872242 181623749586650762))) (.seq (.w4 194991934124921902 180918219522376790 187679163936871554 48767809780520154) (.seq (.w4 183034813909243046 136308554815836478 61713412314010851 159245586938528450) (.w4 111538782468248038 238764746098544506 189649587564907802 183033400870772878))))) (.seq (.seq (.seq (.w4 293265901163453258 157985035504523797 16960879574458698 58476437149258158) (.seq (.w4 24418695173836630 263258609703389230 184439762170087294 182049484011541642) (.w4 136308486042226474 14148496312568638 14007793182249074 161080367004847934))) (.seq (.w4 161356112587982078 112241770041383142 187819918488964182 185986079137010898) (.seq (.w4 17385377155584302 187116076378816526 267583462432510270 159953023927389030) (.w4 158967814506748542 58196959611134282 161080367088342286 16540823297787134)))) (.seq (.seq (.w4 148126638271826054 236791251641762158 112241770041383142 187819918488964182) (.seq (.w4 185986079137010898 245803609191813422 19070460245249954 159497986040332302) (.w4 62849491510166446 331367153067556866 290280241784488978 143486389966019146))) (.seq (.w4 14144510582266086 111115672403517582 136309997750913158 19070460227818522) (.seq (.w4 187819901259546638 154746544291383362 245802763079455942 61579708876689314) (.w4 5559906288861898 181205187934622850 196541687101423775 8800248676554954)))))) (.seq (.seq (.seq (.seq (.w4 70662989087926 334326771964379294 181767987562615906 146582816609211442) (.w4 143486720602345486 148133707804253098 196510309220947026 58196731760155134)) (.seq (.w4 76528343679043198 66078048444683729 110974900499580558 257482372690512979) (.seq (.w4 158964910970835394 143485256192034942 148133707804250414 140813580313892038) (.w4 223004634296783959 205973310883010755 187680246197720374 187538434970688426)))) (.seq (.seq (.w4 26811339801793751 55380203850499114 204844456138703410 46098423156510394) (.seq (.w4 183174035381490146 15557159845433266 141656420359668302 187817565023964438) (.w4 260159339824485586 139120796147846442 5840620835509670 107036467146069014))) (.seq (.w4 196827375441086078 148126603913139414 13581534979625438 48766070156103750) (.seq (.w4 183034813909243046 140815358387097918 271980033642173470 102678037390235846) (.w4 493163428256570 125049779031441574 136589351068569530 183033843276779998))))) (.seq (.seq (.seq (.w4 38492882081582563 33707446687303386 158967913098842550 202452794805917294) (.seq (.w4 139404805278471794 336295825636791850 118574746390568162 58337482126329470) (.w4 196827375441348210 76494211734901974 143486780811317262 13440844613484914))) (.seq (.w4 48771271365169222 139123175733923746 5840620835509670 187538310485316630) (.seq (.w4 183033843276779822 69420255540221094 137152893926967070 33289254303499306) (.w4 8804500549344818 7811817523971126 53128404002209798 319971002709771766)))) (.seq (.seq (.w4 100982758075470246 201889844828243914 223000326446454306 226804804180450346) (.seq (.w4 114071189845250538 143486780808039506 146578504304099698 140813528776774762) (.w4 245803574827095066 194996035709243178 180918219522376790 154746591661724802))) (.seq (.w4 188381391047693478 187115011266909430 37476943123779902 66643425123176274) (.seq (.w4 24427620087699610 201888165443470390 253679324908158986 52989285765683550) (.w4 144616327225478226 73959691243294702 14038991826388814 0)))))))
def a26 : List (Nat × Nat) := [(528,124830520022691672625397898),(1317,10466037830037415471828070979567644),(39,699669399209977870259999275136941637697542),(543,1027553102726951324979712589962),(788,1156298866812630873569221509258),(1584,5196403060814577817526322222920732882125275166),(888,8317925750335040215989356139780408949534960793775004534710808999573877247078576660485),(346,544735933932297736894275657733),(1300,3164402556139676153505282106048517),(99,6224305238557037888411890232698085540133051304194618636719280358417176971755155805153252416736509199549587803797663361879391431123091461)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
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
  let v : Nat := (if page < 39 then (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x28004ffc9ff13fd27f84fec9fd13f527e84fcc9f913f127e04fbc9f713ed27d84fac9f513e927d04f949f193e220a441187d00f311d2c37246b08cf2163c2a2053f0a7814e82990531095912ae236c46c88d6111c214831885b20b62163c29f053c0a7414e019382b1055e051409d8139026e04d00828019 else 0x2888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431285c50b0a1594292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca011401) else (if page < 3 then 0x2908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca39147128e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca231445 else 0x2988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca431485)) else (if page < 6 then (if page < 5 then 0x2a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f129e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c5 else 0x2a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca9915312a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca831505) else (if page < 7 then 0x2b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab915712ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa31545 else (if page < 8 then 0x2b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b12b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac31585 else 0x2c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f12be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c5)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x2c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16352c6858ccb1916312c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb031605 else 0x2d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb2916512ca0593cb27164d2c98592cb2516492c90591cb231645) else (if page < 12 then 0x2d8c5b14b6216c32d845b04b6016bf2d7c5af4b5e16bb2d745ae4b5c16b72d6c5ad4b5a16b32d645ac4b5816af2d5c5ab4b5616ab2d545aa4b5416a72d4c5a94b5216a32d445a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a4cb4916912d205a3cb47168d2d185a2cb4516892d105a1cb431685 else (if page < 13 then 0x2e105c1cb8317052e085c0cb8117012e005bfcb7f16fd2df85becb7d16f92df05bdcb7b16f52de85bccb7916f12de05bbcb7716ed2dd85bacb7516e92dd05b9cb7316e52dc85b8cb7116e12dc05b7cb6f16dd2db85b6cb6d16d92db05b58b6a96d32da45b44b6816cf2d9c5b34b6616cb2d945b24b6416c7 else 0x2e945d24ba417472e8c5d14ba217432e845d04ba0173f2e7c5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97172d2e585cacb9517292e505c9cb9317252e485c8cb9117212e405c7cb8f171d2e385c6cb8d17192e305c5cb8b17152e285c4cb8917112e205c3cb87170d2e185c2cb851709))) else (if page < 16 then (if page < 15 then 0x2f165e28bc497882f0e5e18bc297842f065e08bc097802efe5df8bbe977c2ef65de8bbc97782eee5dd8bba97742ee65dc8bb897702ede5db8bb6976c2ed65da8bb497682ece5d98bb297642ec65d88bb0175f2ebc5d74bae175b2eb45d64bac17572eac5d54baa17532ea45d44ba8174f2e9c5d34ba6174b else 0x2f965f28be497c82f8e5f18be297c42f865f08be097c02f7e5ef8bde97bc2f765ee8bdc97b82f6e5ed8bda97b42f665ec8bd897b02f5e5eb8bd697ac2f565ea8bd497a82f4e5e98bd297a42f465e88bd097a02f3e5e78bce979c2f365e68bcc97982f2e5e58bca97942f265e48bc897902f1e5e38bc6978c) else (if page < 17 then 0x301a6030c05980a30126020c039806300a6010c01980130005ff8bfe97fc2ff65fe8bfc97f82fee5fd8bfa97f42fe65fc8bf897f02fde5fb8bf697ec2fd65fa8bf497e82fce5f98bf297e42fc65f88bf097e02fbe5f78bee97dc2fb65f68bec97d82fae5f58bea97d42fa65f48be897d02f9e5f38be697cc else (if page < 18 then 0x309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c09981230226040c07980e else 0x311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f461e4c3c187730ec61d4c3a187330e461c4c38186f30dc61b4c36186b30d461a4c34186730cc6194c32186330c46184c30185e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a189331246244c48188f else 0x321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d331a46344c6818cf) else (if page < 22 then 0x329c6534ca6194b32946524ca41947328c6514ca2194332846504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a191332246444c88190f else (if page < 23 then 0x331c6634cc6198b33146624cc41987330c6614cc2198333046604cc0197f32fc65f4cbe197b32f465e4cbc197732ec65d4cba197332e465c4cb8196f32dc65b4cb6196b32d465a4cb4196732cc6594cb2196332c46584cb0195f32bc6574cae195b32b46564cac195732ac6554caa195332a46544ca8194f else 0x339c6734ce619cb33946724ce419c7338c6714ce219c333846704ce019bf337c66f4cde19bb337466e4cdc19b7336c66d4cda19b3336466c4cd819af335c66b4cd619ab335466a4cd419a7334c6694cd219a333446684cd0199f333c6674cce199b33346664ccc1997332c6654cca199333246644cc8198f))) else (if page < 26 then (if page < 25 then 0x341c6834d061a0b34146824d041a07340c6814d021a0334046804d0019ff33fc67f4cfe19fb33f467e4cfc19f733ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce819cf else 0x349c6934d261a4b34946924d241a47348c6914d221a4334846904d201a3f347c68f4d1e1a3b347468e4d1c1a37346c68d4d1a1a33346468c4d181a2f345c68b4d161a2b345468a4d141a27344c6894d121a2334446884d101a1f343c6874d0e1a1b34346864d0c1a17342c6854d0a1a1334246844d081a0f) else (if page < 27 then 0x351c6a34d461a8b35146a24d441a87350c6a14d421a8335046a04d401a7f34fc69f4d3e1a7b34f469e4d3c1a7734ec69d4d3a1a7334e469c4d381a6f34dc69b4d361a6b34d469a4d341a6734cc6994d321a6334c46984d301a5f34bc6974d2e1a5b34b46964d2c1a5734ac6954d2a1a5334a46944d281a4f else (if page < 28 then 0x359c6b34d661acb35946b24d641ac7358c6b14d621ac335846b04d601abf357c6af4d5e1abb35746ae4d5c1ab7356c6ad4d5a1ab335646ac4d581aaf355c6ab4d561aab35546aa4d541aa7354c6a94d521aa335446a84d501a9f353c6a74d4e1a9b35346a64d4c1a97352c6a54d4a1a9335246a44d481a8f else 0x361c6c34d861b0b36146c24d841b07360c6c14d821b0336046c04d801aff35fc6bf4d7e1afb35f46be4d7c1af735ec6bd4d7a1af335e46bc4d781aef35dc6bb4d761aeb35d46ba4d741ae735cc6b94d721ae335c46b84d701adf35bc6b74d6e1adb35b46b64d6c1ad735ac6b54d6a1ad335a46b44d681acf)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb4d961b2b36546ca4d941b27364c6c94d921b2336446c84d901b1f363c6c74d8e1b1b36346c64d8c1b17362c6c54d8a1b1336246c44d881b0f else 0x37206e3cdc71b8d37186e2cdc51b8937106e1cdc31b8537086e0cdc11b8137006dfcdbf1b7d36f86decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936d06d9cdb31b6536c86d8cdb11b6136c06d7cdaf1b5d36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50) else (if page < 32 then 0x37a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba137406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b91 else (if page < 33 then 0x3820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be137c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd1 else 0x38a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c213840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c11))) else (if page < 36 then (if page < 35 then 0x3920723ce471c8d3918722ce451c893910721ce431c853908720ce411c81390071fce3f1c7d38f871ece3d1c7938f071dce3b1c7538e871cce391c7138e071bce371c6d38d871ace351c6938d0719ce331c6538c8718ce311c6138c0717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c51 else 0x39a0733ce671ccd3998732ce651cc93990731ce631cc53988730ce611cc1398072fce5f1cbd397872ece5d1cb9397072dce5b1cb5396872cce591cb1396072bce571cad395872ace551ca93950729ce531ca53948728ce511ca13940727ce4f1c9d3938726ce4d1c993930725ce4b1c953928724ce491c91) else (if page < 37 then 0x3a20743ce871d0d3a18742ce851d093a10741ce831d053a08740ce811d013a0073fce7f1cfd39f873ece7d1cf939f073dce7b1cf539e873cce791cf139e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd939b0735ce6b1cd539a8734ce691cd1 else (if page < 38 then 0x3aa0753cea71d4d3a98752cea51d493a90751cea31d453a88750cea11d413a8074fce9f1d3d3a7874ece9d1d393a7074dce9b1d353a6874cce991d313a6074bce971d2d3a5874ace951d293a50749ce931d253a48748ce911d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a28744ce891d11 else 0x3b20763cec71d8d3b18762cec51d893b10761cec31d853b08760cec11d813b0075fcebf1d7d3af875ecebd1d793af075dcebb1d753ae875cceb91d713ae075bceb71d6d3ad875aceb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceaf1d5d3ab8756cead1d593ab0755ceab1d553aa8754cea91d51)))))) else (if page < 59 then (if page < 49 then (if page < 44 then (if page < 41 then (if page < 40 then 0x3ba27740ee79dce3b9a7730ee59dca3b927720ee39dc63b8a7710ee19dc23b827700edf9dbe3b7a76f0edd9dba3b7276e0edb9db63b6a76d0ed99db23b6076bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cecf1d9d3b38766cecd1d993b30765cecb1d953b28764cec91d91 else 0x3c227840f079e0e3c1a7830f059e0a3c127820f039e063c0a7810f019e023c027800eff9dfe3bfa77f0efd9dfa3bf277e0efb9df63bea77d0ef99df23be277c0ef79dee3bda77b0ef59dea3bd277a0ef39de63bca7790ef19de23bc27780eef9dde3bba7770eed9dda3bb27760eeb9dd63baa7750ee99dd2) else (if page < 42 then 0x3ca27940f279e4e3c9a7930f259e4a3c927920f239e463c8a7910f219e423c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c4a7890f119e223c427880f0f9e1e3c3a7870f0d9e1a3c327860f0b9e163c2a7850f099e12 else (if page < 43 then 0x3d247a44f481e8f3d1c7a34f461e8b3d147a24f441e873d0c7a14f421e833d047a04f401e7f3cfc79f4f3e1e7b3cf479e4f3c1e773cec79d4f3a1e733ce479c4f381e6f3cdc79b4f361e6b3cd479a4f341e673ccc7994f319e623cc27980f2f9e5e3cba7970f2d9e5a3cb27960f2b9e563caa7950f299e52 else 0x3da47b44f681ecf3d9c7b34f661ecb3d947b24f641ec73d8c7b14f621ec33d847b04f601ebf3d7c7af4f5e1ebb3d747ae4f5c1eb73d6c7ad4f5a1eb33d647ac4f581eaf3d5c7ab4f561eab3d547aa4f541ea73d4c7a94f521ea33d447a84f501e9f3d3c7a74f4e1e9b3d347a64f4c1e973d2c7a54f4a1e93))) else (if page < 46 then (if page < 45 then 0x3e247c44f881f0f3e1c7c34f861f0b3e147c24f841f073e0c7c14f821f033e047c04f801eff3dfc7bf4f7e1efb3df47be4f7c1ef73dec7bd4f7a1ef33de47bc4f781eef3ddc7bb4f761eeb3dd47ba4f741ee73dcc7b94f721ee33dc47b84f701edf3dbc7b74f6e1edb3db47b64f6c1ed73dac7b54f6a1ed3 else 0x3ea47d44fa81f4f3e9c7d34fa61f4b3e947d24fa41f473e8c7d14fa21f433e847d04fa01f3f3e7c7cf4f9e1f3b3e747ce4f9c1f373e6c7cd4f9a1f333e647cc4f981f2f3e5c7cb4f961f2b3e547ca4f941f273e4c7c94f921f233e447c84f901f1f3e3c7c74f8e1f1b3e347c64f8c1f173e2c7c54f8a1f13) else (if page < 47 then 0x3f247e44fc81f8f3f1c7e34fc61f8b3f147e24fc41f873f0c7e14fc21f833f047e04fc01f7f3efc7df4fbe1f7b3ef47de4fbc1f773eec7dd4fba1f733ee47dc4fb81f6f3edc7db4fb61f6b3ed47da4fb41f673ecc7d94fb21f633ec47d84fb01f5f3ebc7d74fae1f5b3eb47d64fac1f573eac7d54faa1f53 else (if page < 48 then 0x3fa47f44fe81fcf3f9c7f34fe61fcb3f947f24fe41fc73f8c7f14fe21fc33f847f04fe01fbf3f7c7ef4fde1fbb3f747ee4fdc1fb73f6c7ed4fda1fb33f647ec4fd81faf3f5c7eb4fd61fab3f547ea4fd41fa73f4c7e94fd21fa33f447e84fd01f9f3f3c7e74fce1f9b3f347e64fcc1f973f2c7e54fca1f93 else 0x40268049008a010401e8039006a00c40168029004a008400e8019002a00440068009000a0003ffe7ff8ffe9ffc3ff67fe8ffc9ff83fee7fd8ffa9ff33fe47fc4ff81fef3fdc7fb4ff61feb3fd47fa4ff41fe73fcc7f94ff21fe33fc47f84ff01fdf3fbc7f74fee1fdb3fb47f64fec1fd73fac7f54fea1fd3)))) else (if page < 54 then (if page < 51 then (if page < 50 then 0x40aa8151029205140a0813d027204d4098812d02520494090811d02320454088810d0212041408080fd01f203d407880ed01d2039407080d901aa034406680c9018a030405e80b9016a02c405680a9014a028404e8099012a02440468089010a020403e807900ea01c4036806900ca018402e805900aa014 else 0x412c825504a209341248245048208f411c8231045a08a41128221043a086410a8211041a0824102820103fa07e40fa81f103da07a40f281e103ba07640ea81d1039a07240e281c1037a06e40da81b1035a06a40d281a1033a06640ca8191031a06240c2818102fa05e40ba817102da05a40b2816102ba056) else (if page < 52 then 0x41ac835506a20d341a4834506820cf419c833506620cb4194832506420c7418c831506220c34184830506020bf417c82f505e20bb417482e505c20b7416c82d505a20b3416482c505820af415c82b505620ab415482a505420a7414c829505220a341448285050209f413c827504e209b4134826504c2097 else (if page < 53 then 0x4232846108ba116422a8451089a11242228441087210d4218842d08521094210841d083210542068409080a10041fe83f907ea0fc41f683e907ca0f841ee83d907aa0f441e683c9078a0f041de83b9076a0ec41d683a507420e741cc839507220e341c4838507020df41bc837506e20db41b4836506c20d7 else 0x42c285810afa15e42ba85710ada15a42b285610aba15642aa85510a9a15242a285410a7a14e429a85310a5a148428e85190a2a144428685090a0a140427e84f909da139426c84d509a2133426484c5098212f425c84b5096212b425484a50942127424c849509221234244848108fa11e423a847108da11a))) else (if page < 56 then (if page < 55 then 0x434686890d0a1a0433e86790cea19c433686690cca198432e86590caa194432686490c8a190431e86390c6a18c431686290c4a188430c86150c22183430486050c0217f42fc85f50be217b42f485e10bba17642ea85d10b9a17242e285c10b7a16e42da85b10b5a16a42d285a10b3a16642ca85910b1a162 else 0x43cc87950f221e343c487850f021df43bc87750ee21db43b487650ec21d743ac87510e9a1d243a287410e7a1ce439a87310e5a1ca439287210e3a1c6438a87110e1a1c2438287010dfa1be437a86f10dda1ba437286e10dba1b6436a86d10d9a1b2436286c10d7a1ae435686a90d4a1a8434e86990d2a1a4) else (if page < 57 then 0x444e8899112a22444468889110a220443e887910ea21c4436886910ca218442e885910aa21444268849108a210441e8839106a20c44168829104a208440e8819102a20444068809100a20043fe87f90fea1fc43f687e90fca1f843ee87d90faa1f443e687c90f8a1f043de87b90f621eb43d487a50f421e7 else (if page < 58 then 0x44d489a5134226744cc8995132226344c48985130225f44bc897512e225b44b4896512c225744ac895512a225344a48945128224f449c8935126224b449489251242247448c891512222434484890111fa23e447a88ed11d2239447088dd11b2235446888cd1192231446088bd117222c445688a9114a228 else 0x45608abd15722ad45588aad15522a945508a9d15322a545488a8d15122a145408a7914ea29c45368a6514c2297452c8a5514a229345248a45148228f451c8a35146228a45128a21143a286450a8a11141a28245028a0113fa27e44fa89f113d227944f089dd13aa27444e689c5138226f44dc89b5136226b))))) else (if page < 69 then (if page < 64 then (if page < 61 then (if page < 60 then 0x45e08bbd17722ed45d88bad17522e945d08b9d17322e545c88b8d17122e145c08b7d16f22dd45b88b6d16d22d945b08b5d16b22d545a88b4d16922d145a08b3d16722cd45988b2d16522c945908b1d16322c545888b0d16122c145808afd15f22bd45788aed15d22b945708add15b22b545688acd15922b1 else 0x46668cc9198a330465e8cb9196a32c46568ca91942326464a8c8d191232146408c7d18f231d46388c6d18d231946308c5d18b231546288c4d189231146208c3d187230d46188c2d185230946108c1d183230546088c0d181230146008bfd17f22fd45f88bed17d22f945f08bdd17b22f545e88bcd17922f1) else (if page < 62 then 0x46e88dcd1b9237146e08dbd1b7236d46d88dad1b5236946d08d9d1b3236546c88d8d1b1236146c08d7d1af235d46b88d6d1ad235946b08d5d1ab235546a88d4d1a9235146a08d3d1a7234d46988d2d1a5234946908d1d1a3234546888d0d1a1234146808cfd19f233d46788ced19d233946708cdd19aa334 else (if page < 63 then 0x47688ecd1d923b147608ebd1d723ad47588ead1d523a947508e9d1d323a547488e8d1d123a147408e7d1cf239d47388e6d1cd239947308e5d1cb239547288e4d1c9239147208e3d1c7238d47188e2d1c5238947108e1d1c3238547088e0d1c1238147008dfd1bf237d46f88ded1bd237946f08ddd1bb2375 else 0x47e88fcd1f923f147e08fbd1f723ed47d88fad1f523e947d08f9d1f323e547c88f8d1f123e147c08f7d1ef23dd47b88f6d1ed23d947b08f5d1eb23d547a88f4d1e923d147a08f3d1e723cd47988f2d1e523c947908f1d1e323c547888f0d1e123c147808efd1df23bd47788eed1dd23b947708edd1db23b5))) else (if page < 66 then (if page < 65 then 0x486c90d521a2433486490c5218242f485c90b5216242b485490a52142427484c9095212242348449085210241f483c907120da41a4832906120ba416482a9051209a41248229041207a40e4818902d20524094810901d20324054808900d201240148008ffd1ff23fd47f88fed1fd23f947f08fdd1fb23f5 else 0x48ec91d523a247348e491c5238246f48dc91b5236246b48d491a5234246748cc9195232246348c49185230245f48bc917522e245b48b4916522c245748ac915522a245348a49145228244f489c9135226244b489491252242447488c9115222244348849105220243f487c90f521e243b487490e521c2437) else (if page < 67 then 0x496c92d525a24b3496492c525824af495c92b525624ab495492a525424a7494c929525224a349449285250249f493c927524e249b4934926524c2497492c925524a249349249245248248f491c9235246248b491492252442487490c9215242248349049205240247f48fc91f523e247b48f491e523c2477 else (if page < 68 then 0x49ec93d527a24f349e493c527824ef49dc93b527624eb49d493a527424e749cc939527224e349c4938527024df49bc937526e24db49b4936526c24d749ac935526a24d349a4934526824cf499c933526624cb4994932526424c7498c931526224c34984930526024bf497c92f525e24bb497492e525c24b7 else 0x4a6c94d529a25334a6494c5298252f4a5c94b5296252b4a5494a529425274a4c949529225234a449485290251f4a3c947528e251b4a34946528c25174a2c945528a25134a249445288250f4a1c9435286250b4a14942528425074a0c941528225034a04940528024ff49fc93f527e24fb49f493e527c24f7)))) else (if page < 74 then (if page < 71 then (if page < 70 then 0x4aec95d52ba25734ae495c52b8256f4adc95b52b6256b4ad495a52b425674acc95952b225634ac495852b0255f4abc95752ae255b4ab495652ac25574aac95552aa25534aa495452a8254f4a9c95352a6254b4a9495252a425474a8c95152a225434a8495052a0253f4a7c94f529e253b4a7494e529c2537 else 0x4b6c96d52da25b34b6496c52d825af4b5c96b52d625ab4b5496a52d425a74b4c96952d225a34b4496852d0259f4b3c96752ce259b4b3496652cc25974b2c96552ca25934b2496452c8258f4b1c96352c6258b4b1496252c425874b0c96152c225834b0496052c0257f4afc95f52be257b4af495e52bc2577) else (if page < 72 then 0x4bee97d92faa5f44be697c92f8a5f04bde97b92f6a5ec4bd697a92f4a5e84bce97992f2a5e44bc697892f0a5e04bbe97792eea5dc4bb697692eca5d84bae97592eaa5d44ba697492e8a5d04b9e97392e6a5cc4b9697292e4a5c84b8e97192e2a5c44b8697092e0a5c04b7e96f92dea5bc4b7696e52dc25b7 else (if page < 73 then 0x4c6e98d931aa6344c6698c9318a6304c5e98b9316a62c4c5698a9314a6284c4e9899312a6244c469889310a6204c3e987930ea61c4c36986930ca6184c2e985930aa6144c269849308a6104c1e9839306a60c4c169829304a6084c0e9819302a6044c069809300a6004bfe97f92fea5fc4bf697e92fca5f8 else 0x4cee99d933aa6744ce699c9338a6704cde99b9336a66c4cd699a9334a6684cce9999332a6644cc69989330a6604cbe997932ea65c4cb6996932ca6584cae995932aa6544ca69949328a6504c9e9939326a64c4c969929324a6484c8e9919322a6444c869909320a6404c7e98f931ea63c4c7698e931ca638))) else (if page < 76 then (if page < 75 then 0x4d769ae935ca6b84d6e9ad935aa6b44d669ac535826af4d5c9ab535626ab4d549aa535426a74d4c9a91351a6a14d409a7d34f269d4d389a6d34d26994d309a5d34b26954d289a4d34926914d209a3d347268d4d189a2d34526894d109a1d34326854d089a0d34126804cfe99f933ea67c4cf699e933ca678 else 0x539abd5985da70a4e0e9c19382a7044e029bf537da6fa4df29bdd37b26f54de89bc9378a6f04dde9bb9376a6ec4dd69ba9374a6e84dce9b99372a6e44dc69b8937026df4dbc9b7536e26db4db49b5936aa6d44da69b49368a6cf4d9c9b3536626cb4d949b21363a6c64d8a9b0d36126c04d7e9af935ea6bc) else (if page < 77 then 0x5d9caae155b3006540ca5f9782acf35566a6e549a2a0b5266a61d478b0215104a601580285a6056a1a158bad075d0eb581496af5d5ac2b409543adff5fe6a5753fbaf0753f69ebd53c2ec05484a0f5420a8b86066a2d1588ae9959dea2d565d296d5c62ad756f5a7d050d6bc79712ab594f86a4dd6732c85 else (if page < 78 then 0x509aaaad3efa83e5b949f517d8a9de5bc6ab1d5a5a97b5cc0a96978928725d52a45553530955ceea8115e6ad0152e2bcf95c829f55260c0f14992d2460baab0976e2f615c30bf7d5942e465c44b8f53d3b05f5cfca73d75ca9625c86a79d7962d8859fcacb57432cf85148b4bd521ae8454a6bed170d2875 else 0x9f8564928d855ecb6b9549299d4f4ab28d4c72a9059729f553feaa8c54fcb29d3eea92c)))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<10110 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet) (r-5054)) else get4 s27 (r-10110)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 64, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg45 : ∀ i : Fin 64, wantedMask (2880+i.val)=outRhs (2880+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg46 : ∀ i : Fin 64, wantedMask (2944+i.val)=outRhs (2944+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg47 : ∀ i : Fin 64, wantedMask (3008+i.val)=outRhs (3008+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg48 : ∀ i : Fin 64, wantedMask (3072+i.val)=outRhs (3072+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg49 : ∀ i : Fin 64, wantedMask (3136+i.val)=outRhs (3136+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg50 : ∀ i : Fin 64, wantedMask (3200+i.val)=outRhs (3200+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg51 : ∀ i : Fin 64, wantedMask (3264+i.val)=outRhs (3264+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg52 : ∀ i : Fin 64, wantedMask (3328+i.val)=outRhs (3328+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg53 : ∀ i : Fin 64, wantedMask (3392+i.val)=outRhs (3392+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg54 : ∀ i : Fin 64, wantedMask (3456+i.val)=outRhs (3456+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg55 : ∀ i : Fin 64, wantedMask (3520+i.val)=outRhs (3520+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg56 : ∀ i : Fin 64, wantedMask (3584+i.val)=outRhs (3584+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg57 : ∀ i : Fin 64, wantedMask (3648+i.val)=outRhs (3648+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg58 : ∀ i : Fin 64, wantedMask (3712+i.val)=outRhs (3712+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg59 : ∀ i : Fin 64, wantedMask (3776+i.val)=outRhs (3776+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg60 : ∀ i : Fin 64, wantedMask (3840+i.val)=outRhs (3840+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg61 : ∀ i : Fin 64, wantedMask (3904+i.val)=outRhs (3904+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg62 : ∀ i : Fin 64, wantedMask (3968+i.val)=outRhs (3968+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg63 : ∀ i : Fin 64, wantedMask (4032+i.val)=outRhs (4032+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg64 : ∀ i : Fin 64, wantedMask (4096+i.val)=outRhs (4096+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg65 : ∀ i : Fin 64, wantedMask (4160+i.val)=outRhs (4160+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg66 : ∀ i : Fin 64, wantedMask (4224+i.val)=outRhs (4224+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg67 : ∀ i : Fin 64, wantedMask (4288+i.val)=outRhs (4288+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg68 : ∀ i : Fin 64, wantedMask (4352+i.val)=outRhs (4352+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg69 : ∀ i : Fin 64, wantedMask (4416+i.val)=outRhs (4416+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg70 : ∀ i : Fin 64, wantedMask (4480+i.val)=outRhs (4480+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg71 : ∀ i : Fin 64, wantedMask (4544+i.val)=outRhs (4544+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg72 : ∀ i : Fin 64, wantedMask (4608+i.val)=outRhs (4608+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg73 : ∀ i : Fin 64, wantedMask (4672+i.val)=outRhs (4672+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg74 : ∀ i : Fin 64, wantedMask (4736+i.val)=outRhs (4736+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg75 : ∀ i : Fin 64, wantedMask (4800+i.val)=outRhs (4800+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg76 : ∀ i : Fin 64, wantedMask (4864+i.val)=outRhs (4864+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg77 : ∀ i : Fin 64, wantedMask (4928+i.val)=outRhs (4928+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg78 : ∀ i : Fin 19, wantedMask (4992+i.val)=outRhs (4992+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<5011) : wantedMask i=outRhs i := by
  by_cases he0_39 : i<2496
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he27_28 : i<1792
              · have h := outPg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := outPg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := outPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := outPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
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
        · by_cases he34_36 : i<2304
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
        · by_cases he39_41 : i<2624
          · by_cases he39_40 : i<2560
            · have h := outPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := outPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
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
            · by_cases he47_48 : i<3072
              · have h := outPg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := outPg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := outPg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := outPg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := outPg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := outPg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
            · by_cases he62_63 : i<4032
              · have h := outPg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
              · have h := outPg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
        · by_cases he64_66 : i<4224
          · by_cases he64_65 : i<4160
            · have h := outPg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
            · have h := outPg65 ⟨i-4160,by omega⟩
              rw [show 4160+(i-4160)=i by omega] at h
              exact h
          · by_cases he66_67 : i<4288
            · have h := outPg66 ⟨i-4224,by omega⟩
              rw [show 4224+(i-4224)=i by omega] at h
              exact h
            · by_cases he67_68 : i<4352
              · have h := outPg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := outPg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := outPg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := outPg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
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
        · by_cases he74_76 : i<4864
          · by_cases he74_75 : i<4800
            · have h := outPg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · have h := outPg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
          · by_cases he76_77 : i<4928
            · have h := outPg76 ⟨i-4864,by omega⟩
              rw [show 4864+(i-4864)=i by omega] at h
              exact h
            · by_cases he77_78 : i<4992
              · have h := outPg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := outPg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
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
