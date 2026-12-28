import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x59015f0574157043410c042c10a0424108041010304080fe03480d103400cf03380cd03240c8031c0c30254094024c09202440900228088021c08601c807101c006f01b806d01b006a019c064017c0580158055015004f013404a012404800bc02b00a8024006c01a00640180058014 else 0x94024208ec23a08e423808d823508d023208c4203080820108001ff07f81fd07ec1f907e01f707d81f507cc1f207c41f007b01ea07901e307881e1077c1c907201c707181c407041c006fc1bd06c01ae06ac1a5068c19f0660195064c191063418b061018005f416f05b416c05ac166) else (if page < 3 then 0xbec2fa0be42e20b842df0b782d90b602d50b482d00b302ca0b202c70b142c40ad82b20ac42b00abc2ae0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a8029f0a7429c0a6c29a0a602960a502930a0027009bc26e09a8268099c26609902630988261097825d096c2580958253 else 0xfc03dc0f6c3da0f643d80f5c3d60f543d30f483d00f243c50f103c20f043c00efc3be0ef03bb0ee03b70ed839d0e703990e583940de036e0db436c0da83690da03670d943620d7c35e0d443500d3c34e0d3433f0cf432f0ca03260c903150c503130c183050c103030c083010c002fc)) else (if page < 6 then (if page < 5 then 0x124c490123848d122c48a1224484120c47e11f447c11ec47a11e447811d847511d047311c845a115c451113844d113044b1128449111044110f443b10e843910e043710d843510cc43210b042b107841c106c416103440c102c40a10244080ff03fb0fe83f90fe03f70fd83f40fc83f1 else 0x14a0524148c5221484520147c51e147451b1464518145c51514505131448511144050d143050b14285091420507141450413f84fa13e04f113b44ec13ac4ea13a44e813984e413884df134c4cc132c4c913004bd12ec4b912e04b712d84b512d04b212c04af12b04a712984a21280496) else (if page < 7 then 0x183460818005fa17e45f317c85ed17b05eb17a85e817905de17605d717445cd17285c817085c016ec5b516d05b316c85b116ac5aa16a45a8169c5991650590163858d162c585160057f15e057715d856d15b056b15a854d1530546150053f14f853d14f053b14e853914e053714bc52c else 0x1acc6b21ac46ab1aa86a81a9c6a41a8869e1a646981a5468e1a2c6891a0c6821a0467c19d066b198065f197865d197065b196865919606571958654194c652194464e193464b192864919206471918645190c642190463e18f463c18ec63518c463018bc62a18a4628189c6261894618))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1d7c75e1d5c74f1d3074b1d207431cf473b1ce87381cd07301cb072a1c987251c907231c887201c7c71e1c7471c1c6c71a1c647181c5c7141c4c7121c4470b1c287091c207071bd06f21bc46f01bbc6ee1bb46e91ba06e71b986e41b5c6d51b306c61b146c31af86bb1ae46b71ad86b4 else 0x20ac829209c826209482420888212068819205c7fd1ff07fa1fe47f71fd47f31fc47ef1fb07e61f8c7dd1f707da1f647d81f5c7d61f507d31f487d11f407cf1f387cd1f307cb1f287c61f147c41ef07bb1ee479e1e587941e4c7901e3c78e1e247821de07771dd47731dc076e1da8768) else (if page < 11 then 0x247491c246c91a2464918245891424488fa23d88f123c08ef23b48ec23a88db23688d923608d723588d523508d323488ce23348cc232c8bd22ec8ba22e48b622b08ab22a88a922a08992248891223c88e223488c222c88a2224888221c88321d087221c086f2188860214084f2118834 else 0x27b49ec27a09e4278c9e227849e027789dc276c9d927509cf27389b926c89aa26a49a5268099f267899d267099b26689982658995265099225f497c25d897325c897125c096f25b896c25a8965259095d257095b256895925609572554954254094d250093d24e493824b892d24ac91e)) else (if page < 14 then (if page < 13 then 0x29c8a7129c0a6f29b8a6c29aca6a29a4a68299ca66298ca622980a5d2970a5b2968a58294ca51293ca4e2934a4c2928a492920a472918a452910a432908a412900a3f28f8a3d28f0a3b28e8a3928e0a3728d8a3528cca3228c4a2f28b8a2c28a8a2928a0a27283ca0e2830a0a281ca06 else 0x2de0b762dd0b722dc0b6e2db0b6a2da0b662d90b622d84b5b2d60b562d50b522d40b4e2d30b4a2d20b462d10b422cf8ab62ad0ab02ab8aac2aa8aa82a98aa42a88a9c2a68a962a48a8f2a38a8d2a30a8b2a28a892a1ca862a14a842a08a8029fca7e29f0a7929e0a7729d8a7529d0a73) else (if page < 15 then 0x30d8c3430c8c2e30acc293094c233084c1f3058c103038c0c3020c063010c022ff8bfc2fe8bf82fd8bf42fc8bec2fa8be82f98be42f88be02f78bdc2f68bd82f48bd02f38bcc2f20bc62f10bc22f00bb72ed8bb52ed0bb22ec0bae2eb0baa2ea4ba82e9cba62e94ba42e00b7e2df0b7a else (if page < 16 then 0x43650d1433d0c8431d0c543050bf42f10b842d90b042b50a942990a54280c9e3270c9a3260c963248c903238c8c3228c883218c843208c8031f8c7c31e0c7631d0c7231c0c6c31a8c683198c643188c603178c5c3168c583158c543148c4e3130c4a3120c463110c4230f8c3c30e8c38 else 0x46e11b746d51af46ad1a946a11a746951a0467519b4665197463d18d462d189460918045fd17d45ed17545c116e45b11634589161458115e4561154454514f4525145450d13b44d913444cd12d44991244465117443510c442d10a44190ff43f90fd43d50f343c90f043b90e643910db))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x495d2554949251494124e4919244490d242490523b48e923948e122548912234885220487d2194855214484d2124845210483d20d4821204480920047f91fc47d11f247c51f047bd1ee47b11e847991e5478d1e1477d1dd47611d747551d347451cf47291c9471d1c5470d1be46f11ba else 0x4c3930b4c253084c1d3064bfd2fa4be52f84bd92ef4ba92e94ba12e74b992e54b752d84b5d2d64b512d24b2d2c84b192c54b112c34b052b94ad92b44ac92a74a912a34a8929a4a652984a592954a352894a1d2864a1528349f127849d927449c9268499d2664995264498d2624985258) else (if page < 20 then 0x50bd42a50a5423508941d5069418504d412504541050053ff4ff53fa4ea13a44e713974e4d38a4e253824dfd37d4dd13734dc93714da93674d993654d913624d713584d593544d293484d1d3464cfd33d4ced3394cdd3364cc132e4cb132b4ca93274c893204c7d31e4c653184c59314 else 0x53014bf52f94bd52f14bb52e94b952e14b752d94b552cd4b252c14ae52b54ac52a94a952a14a752954a0527549a525d49552514935249491524148f523948d523148552114835209481520147f51f947d51f1462518545d516d45951614575159455513144b50ed43a50e143550c5430)) else (if page < 23 then (if page < 22 then 0x54ed53854dd53554d153354c953154c152d54ad52a54a15275499525548d522548151f547951c5465512544150f543950954215075419504540d50154014ff53f94fd53f14fb53d94f353c54e953994e553694d4534d4d253454ce53354cb53294c953214c753194c553114c353094c1 else 0x5969651594164f592d64a5925642590163e58e563758d5624588961c5849611583560958095fc57ed5f957cd5e757715d957615d6571d5ae56a15a356895a05649584560d58155d157255c156f55a1565559155e557155b555d553554554d552d54955195455511543550153f54f953d) else (if page < 24 then 0x5da57655d917625d7575b5d417495cfd73e5cd17305c5d7155c497115c3170b5c257085c1d7055c117035c096ff5bf96fa5bd56f15bb16e05b796dd5b616d55b516d35b496cd5b2d6ca5b216c25ad96b55abd6ab5a8d6a15a7569b5a5168859f567c59dd67659d16725999665598d660 else 0x612d84a6121843610584060f583c60ed83760bd82e60a5822607d81b60618156029809602180760118005ff57fc5fe57ed5fb17ea5f9d7e45f857df5f797db5f617d75f597d25f457cf5f397cd5f317ca5ee17b45ec97aa5ea57a85e957a25e6d79a5e517935e4178e5e317865e01775))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x650193e64f593364c592c64a9926648991d6471915645190c642d90a6425908641190163e18f363a18e563918e363798dc63658d863518ca63258bf62f18b962bd8ad62b18ab62a58a4628d89e625d890621d884620588061fd87e61ed87a61e187761b986c61ad86a61898586151851 else 0x68e5a3868d9a3568b1a2a68a5a276895a236869a196859a116841a0e6829a09681da05680da0167f19fb67dd9f067bd9ee67b19e8679d9e1677d9dc675d9d267459ce67159c366f59b666c99b166bd9ae66b59ab668199e6655991664198d661597765a595c656d95a65499506515942) else (if page < 28 then 0x6c21b076c05b006bf9afd6be9af76bcdaee6badae26b7dadd6b71ada6b59ad26b45aca6b1dac36b01abe6af1ab76ad5ab46ac5ab06ab9aa76a95a996a49a906a39a836a09a7d69e1a7469c5a7069b9a6d69a5a68699da656991a636985a5d6971a5a6965a4e6931a426905a4068fda3e else 0x6ec9baf6eb9ba76e81b976e51b916e41b8f6e39b8d6e2db896e1db866e11b826e01b7e6df1b7b6de5b786dddb766dd5b736dc1b6e6db5b6b6da1b676d89b5e6d75b5c6d51b536d45b506d3db4e6d2db446d0db3c6ce1b356ccdb276c91b1e6c75b1b6c69b196c5db156c49b106c35b0c)) else (if page < 31 then (if page < 30 then 0x7251c917241c8e7235c8c722dc8a7221c877219c85720dc7b71e9c7971d9c7571c1c6f71b9c6d71b1c6b719dc65718dc617181c5b7169c597161c567155c537149c4e712dc4770edc3870d5c3270c5c2f70b1c277091c1f7041c0c7029c097011c026ff9bfc6fe5bf56fc9bdd6f31bb4 else 0x7489d217479d1d7461d177459d14744dd12743dd0e7435d0b7421d077411d037401cff73f1cfb73e5cf873d9cf573cdcf273c5cf073bdced73b1ceb73a5ce77385cd9735dcd5734dcd07335cca7321cc47309cba72d1cb372c9cb072bdcaa7299ca5728dca2727dc9a7265c977259c95) else (if page < 32 then 0x7709dbe76f1db576c9db176c1da9769dda5768dda27681d9f7679d9d7671d9b7665d977651d937649d917639d8b7619d827601d7775c1d6e75b5d6b75a9d687599d637589d5e7555d537549d4f7539d4d751dd457509d3f74f5d3b74e5d3874d5d3374c1d2d74b1d2a74a5d28749dd24 else (if page < 33 then 0x7979e5d7971e597961e517941e4f7931e4b7929e497919e437909e4178e9e3478b9e2c789de257891e237885e207879e1c786de1a785de157851e117841e097821e0777e5df777d5df477cddf277bddea779dde5778dde27785ddc7769dd97761dd57751dd07739dcd772ddc77719dc4 else 0x7ba1ee27b69ed87a85e837a09e7f79e1e7779d5e7379c9e7179c1e6f79b9e6d79b1e6b79a9e697981e5f))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2136 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 24, refAt (2112+i.val)<7913 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2136) : refAt i<7913 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2859, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2136) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2859, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 137853690569367901 282956111409127326 22735888441481098 231163345531373298) (.w4 52996832036855026 67205670542049746 137151639597026602 57499976603208146)) (.seq (.w4 54538527792504938 55101735413155338 191617988260070938 288761648739585982) (.w4 109289130250279085 288725059851459650 88456657774514002 96899515506298710))) (.seq (.seq (.w4 118580484550235606 109989385926418718 55663366805981046 54959683618801182) (.w4 127723473430844834 177966881311888710 215789781901320298 136167503580430378)) (.seq (.w4 298856557015245087 22597470172290786 54959670779912390 262551327351574302) (.w4 180501814109214046 55664715601218866 141798867297437226 183176972994679746)))) (.seq (.seq (.seq (.w4 298333734980751014 19351406813454545 116325386147791622 104223808977570922) (.w4 189089356276899554 96056228738962698 262554887827031794 52571325300411358)) (.seq (.w4 138419556908469986 178390287797657238 197111861303907338 87894137222010310) (.w4 104641228409473482 93807207544325662 196264021757855270 55664715601218866))) (.seq (.seq (.w4 141798867297437226 183176972994679746 22451448971628198 293089948316831190) (.w4 293130162891326082 285346080141151701 293121246563344522 125327779235438449)) (.seq (.w4 37788026633785126 180923515395839010 34277568400430030 100561215492263434) (.seq (.w4 36811797586319374 30756675306192906 117169403095356766 179373556280658370) (.w4 15558657811390178 32730135435608706 136308382905339522 178815468227202930)))))) (.seq (.seq (.seq (.seq (.w4 291962601909327302 34270577258176527 136589999616230870 118858794221899638) (.w4 125895608516386831 180079120358113410 353160135771318 192459771772732466)) (.seq (.w4 119278524093502418 31460302598511178 284754290710090702 135184999849329282) (.w4 178108812709403154 137189340878410702 125327779235438449 137188052347064098))) (.seq (.seq (.w4 137150282326282021 117169944361635643 288761769104837058 15559191285796501) (.w4 54959670779907306 55522637908484062 177966881383323042 300444943384120514)) (.seq (.w4 228634279701450149 4294432577881986 36102775850997162 178109139143563970) (.w4 115197137036579850 191758819206988650 26814063021461254 5137908316177150)))) (.seq (.seq (.seq (.w4 351863082517262 192464049426465850 241053607282545686 275780960325272325) (.w4 241017074249567874 196126179121242458 64249354313075970 288724866584610390)) (.seq (.w4 55522637908484062 291961596829174686 55241154336461986 177966881383323042) (.w4 233700588852941914 230035975770838102 115053482999218202 18507265367676586))) (.seq (.seq (.w4 212229396693190 37647288873058318 181341406980015158 192459453808189570) (.w4 139264011903766250 178108739846083606 295202390286996446 179373594786338246)) (.seq (.w4 9930812841955051 42292433610014842 27514219811505334 351863048307914) (.seq (.w4 181341406980015146 236794326882911378 178385267021120382 50877908793529366) (.w4 139123102706114206 180925396537377050 196123718284678094 291962610471996674))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55664715601218866 141798867297437226 183176972994679746 194289632981126822) (.w4 116323706690667766 119278202039372906 120125470186474686 292913998442204962)) (.seq (.w4 134338100939266034 71685156439470 37512323996254218 181343146574152754) (.w4 192461777443037042 136871289823888230 180925396539346722 120125431516566478))) (.seq (.seq (.w4 118855714543570178 299850030124700650 55522637908484062 295198559061347230) (.w4 55383064436613226 141798867297437218 196261934523028418 299880430015551986)) (.seq (.w4 139825815068412817 197104456660750226 104189738066187754 52288145284991786) (.w4 120268995052113714 104641361548878154 54959683618670126 141796526537250210)))) (.seq (.seq (.seq (.w4 233700623289226178 201298944344659030 133806216466989986 191761762156217093) (.w4 178812500150387326 74630153986577374 216667629015600146 119278433827096722)) (.seq (.w4 42432354926501911 9923249243625506 86632743917519314 133774777410457110) (.w4 192460119768895042 127298104070444010 128004639166762534 182612472685334066))) (.seq (.seq (.w4 197530508944282646 117167624993051734 292848438887123394 100564634228951841) (.w4 296331322403654490 138841653559501086 288730312749027166 100425107933039874)) (.seq (.w4 186412479299652510 54959670773484246 196121304350004682 99580532707893578) (.seq (.w4 191620036829709870 233698106420563902 295200908629840982 136586988890528451) (.w4 176419782538892534 174308711693226882 171353138536059718 168397569673728754)))))) (.seq (.seq (.seq (.seq (.w4 165582721119097498 162204931201634886 196263515067716606 180501423165346830) (.w4 176842738104210322 192463796156701170 172198310812258082 183456906097923050)) (.seq (.w4 136588801404736503 179800785107617230 191337509684187638 136868141729780302) (.w4 136449154763133354 156575259863751362 153197452765499714 150101133529387234))) (.seq (.seq (.w4 147849256403931290 146301092490580062 145457883010109682 145032960577312534) (.w4 97745379063695586 55666162872553518 64952358834210334 299842896177466662)) (.seq (.w4 88180972271506850 178810485962639810 144049223986779102 142641806120914934) (.seq (.w4 178107627415605198 177968380280639422 291965359347666898 196123705307635910) (.w4 120123473013709298 37085335385186435 96053342245553086 191758661167940374))))) (.seq (.seq (.seq (.w4 180782812111118622 55241154336461986 138846343570723930 275497857584792526) (.w4 278176813463573958 102247462526192542 55522637908484062 177966881383323042)) (.seq (.w4 131946985450704066 186413607906418886 85501857712245946 135039533759930266) (.w4 100560919291830558 291963439577893722 100418764457184446 55100837730126750))) (.seq (.seq (.w4 55664715601217050 55383064436606506 141798867297437218 196261934523028418) (.w4 138416266967063026 196126097696560214 105486206322577062 100983269175269622)) (.seq (.w4 115202758998434094 37085434245874602 211125576074174 16397173711373526) (.seq (.w4 181771569523138322 31035878454531122 138419556961944526 180501272855256726) (.w4 120125431623128082 93807207599377430 9104308373030 0))))))))
def a0 : List (Nat × Nat) := [(937,900759510979969043),(2132,56221396994638892801163283),(2082,167634239876058008372294588842178626518001464828387345),(1668,2497895819702612535838007648544514531456606225),(974,167635518756911964320467141973043531591038989905322001),(2134,40047821084210145349057948673816813585),(70,1471339403112400818992084897118708685679682344496757104657),(2051,82416902659579534841813123589854470163),(950,2497857702926089505833822416345018351376089105),(954,2074143549138774959128882189193277350034432017),(2053,42041886283437128141271385533089873964),(2080,37222278577567535759682881259481333779),(2119,558195977212065637779931636179783842622594360059964901905447847013255340985924467842739232772)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118858798418698525 55664715601223694 104643912709768746 191620036829185566) (.w4 131944902339661758 293086577678262559 156711951490654347 158404881571189126)) (.seq (.w4 160797470444294582 164175268922200558 167130842080154198 169663841995395750) (.w4 171211894239465818 172478484391203110 174026562404946174 175431583647467786))) (.seq (.seq (.w4 100559828253349146 166709072009038814 76496333371413518 185845530609257106) (.w4 183312264409057898 99580532692424138 191620036829709870 233698106420563902)) (.seq (.w4 191758836324471894 151227067817070354 148693715694850234 146864059624657010) (.w4 146298683013662390 62562261074380630 115339828629545098 67206654235582570)))) (.seq (.seq (.seq (.w4 185845522019059390 183312264409057898 183456571232556490 55101920258367834) (.w4 173045750722004506 37788026386453966 298298580684182562 287037734766711830)) (.seq (.w4 194852747044391694 114917590360331590 174061115425888754 115617987800926149) (.w4 83529715896354922 116884397554863090 144471453601043282 143909448539247510))) (.seq (.seq (.w4 4578347197470098 195136884853772258 180219849280126986 283239390113238306) (.w4 178390639890076706 142078834691739606 142502533215097798 114780331770844106)) (.seq (.w4 176842738104210894 84092983879734294 185845998771963478 183312264409057898) (.seq (.w4 179378740144969162 55101920258367834 99580532692420122 191620036829709870) (.w4 233698106420563902 298294062352897110 174061115438866630 5277795506520145)))))) (.seq (.seq (.seq (.seq (.w4 27654918609764446 115339811449144070 83635394676990058 135181928888993814) (.w4 20197970798772982 111818303302602330 100556989318761358 291964178174905310)) (.seq (.w4 84096673166595554 55241154336461986 300407809062016090 54959670779911906) (.w4 55664715601218394 141798867297437226 183176972994679746 204109837383175846))) (.seq (.seq (.w4 26812022692840714 59885735246794070 918365063548330 12180353316487414) (.w4 37506543067139698 181341406944887150 178390287837893982 26673325386539147)) (.seq (.w4 44833834352838678 221880770074971462 194292773474599626 45107466680991874) (.w4 11330826001646490 195133650764234898 32721476780621838 38070648261645310)))) (.seq (.seq (.seq (.w4 239892742054020146 34274889310478194 180918997072549214 180642074765759434) (.w4 292808010384741394 185845595060766498 183312264409057898 179378740144969162)) (.seq (.w4 104646811874828574 287037227845617182 194852747044391694 114917590360331590) (.w4 295200908527737330 117025135240450883 20201681496772358 356119481352974))) (.seq (.seq (.w4 104076525941622942 192461584248936462 173463200103730822 119283510479233370) (.w4 295205791901094934 292810368397546978 55383064436607318 118858798418691618)) (.seq (.w4 55664715601223694 104643912709768746 191620036829185566 131944902339661758) (.seq (.w4 113334157396874218 283378194931846070 126034718017653558 24844266250243722) (.w4 192463989372423510 16397173868368723 283519237424192163 43143361070043042))))))) (.seq (.seq (.seq (.seq (.seq (.w4 118295354403782666 34275112743666738 295202325864846686 114071056547517934) (.w4 93807207544325662 196264021757855270 55664715601218866 141798867297437226)) (.seq (.w4 183176972994679746 133461645345492646 117026152976685334 26955414587376098) (.w4 135179115805606650 16399179531750742 285349094247731062 62707237742643582))) (.seq (.seq (.w4 7811774692527354 42996623395192846 239891307491432882 295205791901094934) (.w4 108863013758506438 55383064436608170 288728946863572514 55522637908484062)) (.seq (.w4 55101920169892338 141798867297437210 298297133207983042 85506709896926018) (.w4 9923902065151750 139123287304378898 288732060705692322 196123718284681322)))) (.seq (.seq (.seq (.w4 55101920077619330 55383064436606490 118858798418691618 55522637908484062) (.w4 177966881383323042 131946985450704066 100278997369921823 66359665110879486)) (.seq (.w4 918292039927682 77616855828729422 130258500541943018 119283510479227690) (.w4 197106355094885702 12877637050373610 192464049426464778 136168994102251298))) (.seq (.seq (.w4 118858252955620438 173503048796407538 50174458659413385 41171885337281798) (.w4 180074615092088618 283235297084380162 31318268126630930 37506542921253838)) (.seq (.w4 51159535198733334 192464049426464778 136168994102251298 118858252955620438) (.seq (.w4 136588801404736323 136872501084751310 287039779282816806 104640373531806314) (.w4 55382162373544742 55522624982156846 114918007021569562 196267436371152830)))))) (.seq (.seq (.seq (.seq (.w4 131946985450706010 228628192918741122 242005204533320746 70405255922702) (.w4 252838533626927138 74662901923388262 289006698052520006 126877940348160414)) (.seq (.w4 24844249186241998 178812414405053690 182610557002519502 52574460623787086) (.w4 192464105344930794 131947380489257934 28078268291587054 124349819648147694))) (.seq (.seq (.w4 77201480075150202 248053317363895106 202031596088395570 56790611181242982) (.w4 55381874608900166 84233948806972942 85504911410795858 191618172880881390)) (.seq (.w4 196261930329248786 233700593211741274 182893939012734294 34276182034027602) (.w4 127861612523753014 295204559202227286 83958190592790235 55100399604009574)))) (.seq (.seq (.seq (.w4 27662366318072062 114630815309169562 180214355987070990 42855894536887758) (.w4 232575157245254366 41174732906497118 216387970832204242 128564651291771854)) (.seq (.w4 251572162532150826 178390287943541022 183178849895257098 292843194772821446) (.w4 7530608869048545 179369978323342370 138841391413007710 180926856960216958))) (.seq (.seq (.w4 196123134060729298 99580532707888030 185852853528888878 55383064510666186) (.w4 183316168700397090 194852729863998194 114917590360331590 85359839240888426)) (.seq (.w4 72554296350148342 31182478450303278 192461777368843410 275497870557777762) (.seq (.w4 99580532675515846 185852853528888878 55383064510666186 183316168700397090) (.w4 299033655619029746 0 0 0))))))))
def a1 : List (Nat × Nat) := [(498,6510851576754296444030572866707468),(1087,19184931856675895584714952943489581325052827790757490998902793),(1236,7771616781288267416241220576549230885210420204338257052460507129289535643228053856273),(2080,4543735173088250400610433471086611),(2052,40047557412886204571707148330290274321),(2124,10684712235801533368138724470327388543087313934311354796149908664710488081)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141798867394434465 288872604865991618 299040987199774850 22588377625854165) (.w4 126034554763411502 180923914657797154 179375372946445266 16396607000846623)) (.seq (.w4 217654775728770818 180921616922911006 291965432349791174 24849269005718506) (.w4 180074910334160122 1618981518115026 178812427238051594 40181847037018986))) (.seq (.seq (.w4 85357787089538518 117031929731419646 72834933784774986 43136282971151902) (.w4 30756675306192906 291965363632674142 3839180164894002 43561750899523602)) (.seq (.w4 236790873738379394 194575511177855442 133777624978361846 180927166105851910) (.w4 180642010341118918 196123718116641998 99580532707887446 185852853528888878)))) (.seq (.seq (.seq (.w4 55383064510666186 183316168700397090 194852729863998194 114917590360331590) (.w4 131950331281612906 95494682168631494 299000464109278790 98590229377785874)) (.seq (.w4 196264099067004446 55241154336464246 177966881383323042 291968855443184114) (.w4 299036005085547714 130254759622543413 180080194201387458 7960376145153278))) (.seq (.seq (.w4 111956682851419338 136593710385792146 252556336990458914 125332606776841194) (.w4 299000953813536562 265364161668520026 99574635874423970 55382484496091890)) (.seq (.w4 55522624982156846 191619611757708826 178390223353353170 114780331829170110) (.seq (.w4 183316593867301062 183176973071357382 299040914172874406 24844266457206293) (.w4 257621636852943766 141796526537250454 183316568186622914 183173743239302442)))))) (.seq (.seq (.seq (.seq (.w4 261461054148253022 55384073678428613 127440808648445674 261422837650103306) (.w4 118577353519603818 192464105344930794 7642987901423158 22597324246943142)) (.seq (.w4 258190007052213470 54539665922132886 191619611765709978 178953173365624002) (.w4 177966881371001802 183316593867300970 127865482217068006 196121596475151446))) (.seq (.seq (.w4 33144577469549686 4582925706398922 4855677451568058 1759903863341058) (.w4 231591472151593402 98729038248483270 257763624293305894 261420681576385214)) (.seq (.w4 178953173365625878 180782812254114762 197249605138587754 192463989381467434) (.w4 127865993326953322 118437229197759574 68047883668750338 298857257081701558)))) (.seq (.seq (.seq (.w4 116883242265936154 197533974982497302 179373594847155682 183173743100892510) (.w4 128002002212028882 128283820634084806 65374866541612586 127440478148565262)) (.seq (.w4 103374981794956006 55100399652112726 54538635125525226 114918007029570698) (.w4 183178751169859518 196123284401624522 187817796832007654 128569281387893834))) (.seq (.seq (.w4 292813469300104454 4546647285763750 73862902519182 86625880480220942) (.w4 54818546710415090 298859060888800718 134334729360838166 178390287779693250)) (.seq (.w4 120125474404769898 41174848771134442 128286114039006674 295202866981438314) (.seq (.w4 95494412551523890 298578080032129767 83953706649716246 256782434563983738) (.w4 26110693264656118 16403779421145754 128564634306416190 183033005703106090))))))) (.seq (.seq (.seq (.seq (.seq (.w4 178112227471594574 295205791903323082 196123284400837718 38183980581457574) (.w4 22171628520669206 24846804842258442 178390227707827222 296472342425863618)) (.seq (.w4 86773249465454166 83530136857020634 107595723500095818 192459251994658838) (.w4 180926448800829182 291965428054823902 84092983718778310 93807207567657386))) (.seq (.seq (.w4 196264021757855270 54959670779911906 118861615794817882 55522637908484062) (.w4 177966881383323042 131946985450704066 34278221238608002 38249542197511070)) (.seq (.w4 51862758775790301 1760449349720799 221880035710275166 352966865387886) (.w4 180923914817438770 299037452484940746 15551546215702553 130678831834792826)))) (.seq (.seq (.seq (.w4 79736375218868082 83670985999321310 87892784223684342 295205791901615166) (.w4 80011828444206534 55241154336461986 104646811777832026 51864884803864094)) (.seq (.w4 99580532707893258 191620036829709870 233698106420563902 296472455022842966) (.w4 40329062357311795 124623520555008050 11329761068259490 37506551384178914))) (.seq (.seq (.w4 179375372945916978 83530136813605971 72834933784774986 125753071184185794) (.w4 294920992622450014 296468993434787190 291965363632676874 292808006165536966)) (.seq (.w4 185846509902301526 183312264409057898 104646811705742794 99580532648379934) (.seq (.w4 191620036829709870 233698106420563902 283201668576908374 296499697925686222) (.w4 265369534668803561 30751195168837414 87050296350412406 196126698988969698)))))) (.seq (.seq (.seq (.seq (.w4 55101920091119746 55383064436606490 118858798418691618 55522637908484062) (.w4 177966881383323042 131946985450704066 79869063919339947 83670985890794750)) (.seq (.w4 107595723500100414 16396868810508310 275497861976626526 180501272852501526) (.w4 43143879647792434 37788516025434122 30760188723138438 179375372948411742))) (.seq (.seq (.w4 50033669656583303 43003959464361990 194575511163831406 217654775642003890) (.w4 83672008331825010 87892784223684342 178390201939985470 51865426190472206)) (.seq (.w4 256956943411257354 16397173708489909 43136283112705534 30756675306192906) (.seq (.w4 51867208498484574 298020351665345514 231447049587590014 83535540048830654) (.w4 196126599981113354 196261934523028642 83566510981454322 125326976047585277))))) (.seq (.seq (.seq (.w4 37796114058903562 296468993325207334 83531859141530974 287039779115698602) (.w4 84093658009635434 55241145711003174 180923987714180650 178810485962511686)) (.seq (.w4 291965350711333838 196123284400840902 292808371225696754 38921287851870635) (.w4 21604396361521190 47076692002537790 36663002666042466 32588114026628110))) (.seq (.seq (.w4 178390206233121754 245066537917025618 270570387706676974 54538635107829278) (.w4 114918007029570698 196267337586905022 127443385724769370 241619804180880907)) (.seq (.w4 1760449349752797 270997968889250234 270575193914284974 7952013848942754) (.seq (.w4 37509222854098946 288587754056647730 178390206232335382 192463989373608042) (.w4 196121596521287226 182892392820182578 252024026 0))))))))
def a2 : List (Nat × Nat) := [(2119,12053212427713787153093377088491829111774925425881057501274129),(2080,475421870276225646249183019027),(2050,38388006936204050967257107),(271,304927232154897462164185613702028727681043),(2106,314474552821496183212243943443),(618,475421871567511242207733743635),(1719,2609418601341619120185076821176351261540376593),(1716,703199211797192435567933259795),(1922,238224742441246578798046972874670653726737)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 72101036810379461 126736283901430694 48486141369978146 27234192427916014) (.w4 126874847971705050 288445582142147830 180921608274248326 291965363630838746)) (.seq (.w4 182751290272847342 192464105344930794 127580116072205878 245096331218814955) (.w4 54819818057964314 257059880868840990 196123705307632726 290800831482107366))) (.seq (.seq (.w4 127860946736971822 11898964252723203 12738089194161510 211121310466298) (.w4 1759358195531926 260016008096317882 65380172117646870 178108812812814786)) (.seq (.w4 114776930215465930 30756615260278098 72135820488150578 295202471907888694) (.w4 249360555022552742 128282222823283097 24840860398328122 39478302382427386)))) (.seq (.seq (.seq (.w4 51869149774552586 128004639214081374 87051868351958578 178953173368250498) (.w4 196123280198013902 63657465973771942 232431709440771750 111819235304217682)) (.seq (.w4 64252262187993502 105625162246720534 352966905497102 180923515385480242) (.w4 118293121169560526 196121725268205426 124765692662975794 55383064436613226))) (.seq (.seq (.w4 100562924932498978 55522637908484062 177966881383323042 127021173358267586) (.w4 67628109521063614 85504584969420826 191754959003261090 178247995586052538)) (.seq (.w4 57071012287553642 37506542845363742 124764129176650510 36811861927468306) (.seq (.w4 179375463009419274 118295732496569366 34278222203917314 287037734783225518) (.w4 194852747044391694 114917590360331590 131802262133348850 131946985505754794)))))) (.seq (.seq (.seq (.seq (.w4 113367266048907231 100987795892275626 283238002913777630 132365212000394514) (.w4 295197820398406998 54959670788688918 181341406944887830 180922072274636082)) (.seq (.w4 196121725324170190 99580532720864222 93807207544849966 127021529674352166) (.w4 177966881383325826 233700588852941914 9894800540243030 294215763230526722))) (.seq (.seq (.w4 294918321219114566 106898113302961526 197534073872518846 98590633013482978) (.w4 93807207544325662 196264021757855270 181341406944887010 55664715601218866)) (.seq (.w4 141798867297437226 127022715140903874 180923631303726058 292808379824280526) (.w4 124736591038191046 132371706233692090 352086630408426 185847480641979442)))) (.seq (.seq (.seq (.w4 98589649369636830 55241145711003174 192463989312914986 132226901259392418) (.w4 191619611848936986 177966881371000002 196123284400840810 292843555597785586)) (.seq (.w4 77901320192068493 261883305332378942 178526214797197525 200312338801562586) (.w4 74805958714656782 127865954604221982 114917590360331590 252560193880889311))) (.seq (.seq (.w4 214980054678044714 118290866239772762 12737771375363078 211125570306270) (.w4 42855877357273090 31033662055585394 114776938805268318 181627280020938950)) (.seq (.w4 180499456160109606 41171159383479646 99580532841058146 104645454437090862) (.seq (.w4 127865954604221982 114917590360331590 275499223628189546 229443852150445510) (.w4 214980132219849370 55100416852560490 138843478695937570 114918007112273458))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183319488658214846 292808371225696754 131386152816252895 55101920258366738) (.w4 55664715601217050 141798867297437226 183176972994679746 116322070525681527)) (.seq (.w4 249177018129386962 283241288621297046 126031677148831878 36803997813776490) (.w4 181341406944888010 178390287837893982 32721690568655822 87086777842073646))) (.seq (.seq (.w4 30753797756882441 181341406944887010 178390287837893982 76915251628379287) (.w4 140248749229543046 291962589179219094 352086470101070 179375802445530162)) (.seq (.w4 287037734766711830 233696293830462222 57072554244511834 191620036829185566) (.w4 283413624182083518 105522211910389257 135321678534874677 105486009793842326)))) (.seq (.seq (.seq (.w4 89729058817646454 54959670779906390 55241154336461986 352086569325658) (.w4 179375802445530162 287037734766711830 194852747044391694 114917590360331590)) (.seq (.w4 4688170648803826 232431460505950562 112806871631993614 252272001595936090) (.w4 102249794772732806 119277398904610994 197390342626939846 108862781829482934))) (.seq (.seq (.w4 185845530609257374 183312264409057898 5138041487562186 633359534981130) (.w4 179375802445530170 287037734766711830 194852747044391694 114917590360331590)) (.seq (.w4 113407879329552882 100986417315121213 195136068876830734 96055279334395062) (.seq (.w4 64249401545525650 60166953507948118 194852712683603902 114917590360331590) (.w4 15836975777549514 180077088871227494 52292917162216778 30753810639684558)))))) (.seq (.seq (.seq (.seq (.w4 353160163295234 179375802445530162 291961992080987158 63687993546835090) (.w4 283377005183437974 291962589086158014 54959670788688374 55241154336461986)) (.seq (.w4 287037734783358042 194852747044391694 114917590360331590 200313279462709746) (.w4 232009299465930766 87046374918658490 191620784219422766 63655610542920718))) (.seq (.seq (.w4 52291057240835826 139123265943179126 196123288619917174 57071334575114678) (.w4 287035784736738206 185845547789650702 194852738454194794 183316009701020998)) (.seq (.w4 183176973070437570 37789435117477751 192458564886921426 248475645741305354) (.seq (.w4 265369534462105978 185847480737008938 98589649369636830 55241145711003174) (.w4 180923987714180650 178810485962511686 291965350711333838 196123284401624522))))) (.seq (.seq (.seq (.w4 179375519026451942 77900478516469623 252838812811200022 181343752033338474) (.w4 498072359869114 7670440293367810 124349819448132514 87472014933562390)) (.seq (.w4 30757014740476010 195104690967086030 96061270813769778 56934522646628082) (.w4 54818916083762974 112381601101973998 178106798532921510 114776852871975882))) (.seq (.seq (.w4 67909353643642118 21470585749866898 202170782901536146 47781938790080094) (.w4 351845902648522 283235348548752382 180782747831964706 34275451949354326)) (.seq (.w4 251572175346533522 268460308867750339 244116073524037746 182753360334490490) (.seq (.w4 244148272906310734 64107663441856269 4577466857883158 260012563438313786) (.w4 252875521944393030 0 0 0))))))))
def a3 : List (Nat × Nat) := [(464,42207410929173094560732749043268534318),(512,505128805511531592681370312721),(2080,7084121721042649743379),(1860,149916136770212030999699631),(1794,85835910111118946495258641),(1527,433317401719790704128145227795),(869,22498683684723004507536663349278489068599542735992462520844307),(618,703197094000076111745608998929),(749,5760828316922476073118486826737681),(452,1551061356062123731055717524295548332236601409763743498259),(2013,273619094179655647319727688231819336114193),(1710,23112291894752833630988738122498025056340002627601),(1630,23112682171408260098485403363282580362625535860753),(1648,326708293934330142215093173553948577234963),(1734,3359420312867781782146874692228192049001512832553355427859),(1796,31583668423829122990097226139318806310437217730495488219008686792475432551725529315827729)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 128001684216421393 126706640993848522 182753652504987630 60309751561163846) (.w4 67342916213868390 217370740838433490 229617101415977986 114631816231327366)) (.seq (.w4 43566445296156690 16262784423363778 96061051782892694 71990083833890546) (.w4 232006950224463390 229476389664392654 34276925019326866 115339815746739182))) (.seq (.seq (.w4 183316568085302462 179378838899985750 128001684288769606 131947380642750326) (.w4 98840249087760350 204705664046271230 285345483235200290 197249605198222290)) (.seq (.w4 112528531913903402 104358529336907451 203443884226185830 177966881311888710) (.w4 119277123938358730 271137847393295571 96759937498291398 181341140898356382)))) (.seq (.seq (.seq (.w4 8092407728374826 270712194731933914 178390287781922982 291962589099003070) (.w4 196121596475151338 128571042258947370 292812992555712558 259632042480963238)) (.seq (.w4 9788962966143321 42573221466148370 180077166212745366 11329760808998586) (.w4 353160135770258 178531025328079922 178390206232990662 291962589085895870))) (.seq (.seq (.w4 128001684288771050 124341620476941766 270392293685403846 204743305224460778) (.w4 49758409706380821 21611405709870466 5005314084634630 114771904941850762)) (.seq (.w4 128283476915323754 268745310091255255 89867094760426682 55663341154928978) (.seq (.w4 98307474322294294 97884613312449274 39342375135419442 259594212172431726) (.w4 114918006955900974 196264017577185214 120125465878664674 182893943307700662)))))) (.seq (.seq (.seq (.seq (.w4 118577319095501674 240734907930052518 292810905349721670 195105266648420006) (.w4 62565748585201714 56931056565821542 54818950424758046 96478552689281770)) (.seq (.w4 259593812904315282 128571042218314878 114918007040319350 177966881370870726) (.w4 196264017686367422 291962589038187610 278171873256120450 43285095134072446))) (.seq (.seq (.w4 36943597136183518 34270581503230994 54959670779905470 55522637908484062) (.w4 177966881383323042 183173743289896130 23580347566825335 290277445882285346)) (.seq (.w4 283379156967951038 291965376515345906 292247955405086918 93803213224872690) (.w4 118860821229012518 55522637908484062 114916486600136098 177968144044333554)))) (.seq (.seq (.seq (.w4 196126097600877578 283415561215086246 65656742106826453 114915051961784802) (.w4 197249184308859922 65691131866057930 278028027130611053 54959670760774014)) (.seq (.w4 141798867235050914 278063138549601218 118291862671529385 188945848632549086) (.w4 130537188222899458 119277398904605530 87474372888038590 76492785845870698))) (.seq (.seq (.w4 55101920087967318 54537673021785626 55664715601217034 141798867297437226) (.w4 127867140071035842 117025159930418262 88632948904231250 85818254869864169)) (.seq (.w4 291821907339185313 63546470130059402 17383105062177158 43003495342869690) (.seq (.w4 278031136679599890 138416266885923790 117308362405645518 64249401587599798) (.w4 55100777644230230 262551327351440922 55664715601218866 141798867297437226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 180501259920936130 180924026574280030 62559886002951118 183176973159833706) (.w4 278029861310602975 54959670774275958 191623009014453666 291965350711332034)) (.seq (.w4 131946985450709190 290807484504809602 30760188671492142 262828399850856159) (.w4 8380024508317718 87046185962635494 130679012132193182 114639169102876150))) (.seq (.seq (.w4 120263626392148750 278170766124719106 104641361548873010 55522620687714430) (.w4 114918007021569562 177966881371395014 233700623288309218 119283931372262486)) (.seq (.w4 72131868225931430 51730121644875499 139122844922217338 287037734845357790) (.w4 194852747044391694 114917590360331590 183175826390718962 117025740648914223)))) (.seq (.seq (.seq (.w4 47224679440649694 124625260181392870 42436151746036162 126031677137296298) (.w4 119981378254343686 353160174175082 179375802445530162 200941576265339926)) (.seq (.w4 30757272272969801 1618705749483626 289993432338735382 113086181986867810) (.w4 199783240711343242 118573436415975482 93810295747714350 84093658014354190))) (.seq (.seq (.w4 55100425402255862 194852729864390178 114917607586602730 291965350711333850) (.w4 196123284401624522 183176973071488486 281408119158512943 185988540296922978)) (.seq (.w4 1339009755971718 76323948265618 37506594334113810 181344245953135674) (.seq (.w4 180923914677199082 115339815744115670 115199108263906494 95210652541454218) (.w4 54537673021785974 54678187172365834 93807207551405362 196264021757855270)))))) (.seq (.seq (.seq (.seq (.w4 295203442651766062 119281045169446626 114636454729946594 102253484195257102) (.w4 291962588987853726 287035784736737406 194852747044391694 114917590360331590)) (.seq (.w4 292808371225696754 79731298551497143 153197414042633910 156575199730667798) (.w4 191196746423669114 162345621442597322 152071900760183334 150805297712534122))) (.seq (.seq (.w4 149538711855764118 148272125998994114 147427744017617642 146583357741273874) (.w4 145457509373514554 144472377018487650 143909470014083982 185988969745680226)) (.seq (.w4 199497393479160750 173886580851019738 194710368980243334 130675713749357974) (.w4 15415000702851114 189087767236905074 252275390469444858 77906688902761350)))) (.seq (.seq (.seq (.w4 142642905665441086 178107627415605198 178248377834213314 196123705231740110) (.w4 180641653876659662 180923438075286130 179375183882816854 147565328999191646)) (.seq (.w4 57071385902650318 55100777635449490 54537673021785626 60731458262730250) (.w4 287037734651495958 145735363608382222 55383064436606706 141798867297437218))) (.seq (.seq (.w4 196261934523028418 262836169583827442 131950331212799862 291787441389248710) (.w4 15836620431494306 43137214893989718 41166932967489538 139823847914669498)) (.seq (.w4 192459454052373538 87472014933562390 291961992081902930 178247617614487383) (.seq (.w4 83390433425200146 76915659735501290 179652303682866818 70375213826894) (.w4 39907717315364038 31315085625202070 139125649535868814 112839908493827926))))))))
def a4 : List (Nat × Nat) := [(1796,7012983177252323894212354935388821510863714465798920541003696514818793489),(805,15643744294798763556883),(91,189339001126952365858332468510760782533815011018801171),(1454,277697497592223224873416009023293938098188),(1527,52895190639620687919317011),(466,23805295638576392255508866284784048744242387556695090889064467),(629,20691755017277980782004540818104567003546493402172172563415052),(609,762632726537889074525671882771),(2013,52895190423447905805533203),(1975,304926899239423751340424696591989086511121),(1978,510092957416718217639157194769),(1427,830097663695201594547308356202479695689618472585429378542053224928375280884670481),(1867,273619094179640792039293157156667965726737),(1276,1486246156383641619),(801,157627115794807703510385266260391429604431994641159028538022655932222617922862144943239837956061602760962458909810694)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 93810295679685793 89723471089961742 55241145711003174 180923987714180650) (.w4 178390201878517062 196263858629710862 183176973070308442 119981378254343510)) (.seq (.w4 283382953718125546 291968928409917406 20477640741986434 38915451026219006) (.w4 39056201399862094 36662117864243518 41589132591170574 34278625796883258))) (.seq (.seq (.w4 251569198915847614 112806828720983606 196126698883191754 214980175034257062) (.w4 265369533429292918 55383210379777186 196260104747681310 41628702298674266)) (.seq (.w4 104364744112805901 117310295204629326 256321259260810458 259175835346601510) (.w4 93385532146125470 113084949252736526 197249575137646026 67908507624217074)))) (.seq (.seq (.seq (.w4 191615359740087594 93418014902390718 42440287713040869 116321881435475494) (.w4 118432918075415578 103374981811738906 98306817146947710 257058686868064866)) (.seq (.w4 114918007008597654 141798463555048390 197108841944126402 118574003445240922) (.w4 192464096806114522 208963900880916022 76916325262367761 226097667933146446))) (.seq (.seq (.w4 103515324036226042 55381874608376342 294923157208763114 208926710666562206) (.w4 128283794779735150 128008603330480734 112802366261105882 283380406984050570)) (.seq (.w4 191616759918169426 177966881373228226 196126698823950442 120123473013709298) (.seq (.w4 265368245034262658 290838059226695590 291963727083145642 295197820548355162) (.w4 93803213224872690 352086437987878 287037734769460274 194852747044391694)))))) (.seq (.seq (.seq (.seq (.w4 114917590360331590 132087606875593202 192463959365456982 131947380570263214) (.w4 122802059499576335 100982800794323970 114495902022042626 132506284502615502)) (.seq (.w4 106899109705222826 132364653898829502 115195706579289842 71491918306318) (.w4 181341406979489802 93810295747710258 57070947854519054 55663366774000662))) (.seq (.seq (.w4 55522624982156814 30756615192643082 132226901318112606 180926977160449562) (.w4 141798463496066374 295200384643044290 196123288683746762 292843555597785586)) (.seq (.w4 133355051670900349 19916487266474714 45954730610199798 27656340517101174) (.w4 633333754429478 42855894536880130 31033116760147118 110698626802454370)))) (.seq (.seq (.seq (.w4 197534073708024774 54537965120984554 181486534058771978 192464023732165926) (.w4 178390287853493910 116604344256499558 196261754075024318 88462271116941974)) (.seq (.w4 279724668288043726 292808585974319886 105906637223431222 127865954604746286) (.w4 114917590360331590 183173996692968910 6263794447126182 32300677384052342))) (.seq (.seq (.w4 118578822215303954 138559512602280822 24286354405793506 180640721868885866) (.w4 104641803846885574 118860821346587694 196126097600877578 239469069292999702)) (.seq (.w4 287037378220068186 55522637908483854 55102083290436702 191617992555038234) (.seq (.w4 97323480204251070 138987179878195314 131946985350045826 243411411205395951) (.w4 180918524487335978 31036118894318554 48914881323434918 42995304840234314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 76921891677603010 31033619283906174 298156593310142314 125614236447741618) (.w4 54537965120987334 55241154336458250 118860821346718766 196126097600877578)) (.seq (.w4 119559724191912982 196402397145533466 109286329980489574 99580309526219750) (.w4 88459109972903470 194852729863998518 177966881383321138 233703518004251842))) (.seq (.seq (.w4 131946985362497642 37225277381124226 31877855014224662 178530956554732098) (.w4 67632250015158046 281408835558280398 94794762328675610 5984953355796506)) (.seq (.w4 36803065839294926 492591947252942 274369157373560114 31041470372447114) (.w4 197526334127804254 119559724154948954 239468171647980582 118856079778188314)))) (.seq (.seq (.seq (.w4 99575005241614094 76493730529086518 54959683618670126 192461485477267922) (.w4 275502552074227566 178530956618175510 180782812254112962 295205791900700606)) (.seq (.w4 196405150207645130 292808371225696754 37789435117478003 118861474181482922) (.w4 55664870045458398 194852729864390174 178388273509635094 183176973053398974))) (.seq (.seq (.w4 39763873716474858 249457200499459114 32724165436709354 124345498961248302) (.w4 180923914912992838 291965363630183366 292808371238671446 295205800354059242)) (.seq (.w4 281554104010247486 55100425448131342 139687903626069546 191615510001684350) (.seq (.w4 196123121141353666 292808371225696754 205271556165633323 178108722501452918) (.w4 205301311531191486 124625260065785969 293793305905403594 119559724143414514)))))) (.seq (.seq (.seq (.seq (.w4 279723942267918998 125330596753508818 27514421663697322 37506551384179914) (.w4 118861761944290354 105907822850413730 55382536084982542 55522624982156846)) (.seq (.w4 180923987927434778 141798463496066374 295205791842374594 196404763660457418) (.w4 292808371225696754 192459935084778474 498072563781075 1619479703525866))) (.seq (.seq (.w4 270290261264369142 180921840298167758 31318117861495758 124518912583999602) (.w4 87053208257102045 139260245141291054 46517538926956022 131947380644975630)) (.seq (.w4 180080193135288434 7951807685399954 16395928351343818 139826970432963634) (.w4 281552653443470370 279724341848116530 109989385926418398 55100425402256286)))) (.seq (.seq (.seq (.w4 88455188667762210 194856926024368174 136449275012648854 180921840298692466) (.w4 178810485962511686 291965350711333838 183316568189635774 233700593223537758)) (.seq (.w4 179378864711210070 194147503814844530 53128876449668978 5139574878965206) (.w4 181341406944887010 114776865793316190 231760453263234026 201324979272352721))) (.seq (.seq (.w4 1619222247702746 125753208865103802 32589217772932898 180642023089184922) (.w4 183319488599888914 93803213224872862 287037734652020262 194852747044391694)) (.seq (.w4 114917590360331590 183175826390718962 30751190868597179 124489380243508730) (.seq (.w4 131947380540645574 109251275580317826 126596753322876358 352086467611574) (.w4 118861761944290354 231762321812165794 0 0))))))))
def a5 : List (Nat × Nat) := [(295,14278793333478941499538),(723,735052452956856166363622308633472333512800),(663,343044673413718862816299272727872391200787),(1484,99968152520081181637678882158829314185510387496603490179534756740255051005971),(2080,571996738181922835),(1729,277702315962627833145759386823518398447635),(2061,1025091429740473915106923856025),(2076,6456702738955529093139),(2017,2241445421348594202307567014540631472104169489),(330,4888494040646484649657069396557843),(884,554655172496254892280912281619),(1646,309119637750872811083271251237803174452881043683135052625922134226716139312985164496128590846271405842449)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 55383558277503417 55522624982156846 191619611757708826 177966881371000002) (.w4 233700198074619338 291962589082358870 39337272772958651 32721700335714306)) (.seq (.w4 124349819566096430 178390287850084794 231760414746416214 93810072486093081) (.w4 55663366816598798 54959683618801182 128005004249339298 177966881311888710))) (.seq (.seq (.w4 46520810743105974 124490557207158982 196404755117449346 196264021877265862) (.w4 298118605541019302 99574635867610566 55100425402256438 194852729864390178)) (.seq (.w4 46517650599776150 177966881311888710 196404763660457418 292808371225696754) (.w4 46557834299115958 52855523435159409 87050000061238782 181341406944887010)))) (.seq (.seq (.seq (.w4 179375372948411742 118854486152121246 55522637908484062 177966881383323042) (.w4 196126187833593026 231760453263234134 39900690749265521 194429087253200910)) (.seq (.w4 217653182369174938 31321162939830146 180642010340987926 54959670779909098) (.w4 55664715601218866 141798867297437226 278456252611236802 290805908222186950))) (.seq (.seq (.w4 139122849116127278 295200680767199674 292808371237753942 288867518559920242) (.w4 258329781321698766 111396730755288118 136868888995629522 194859868099514166)) (.seq (.w4 177966881311888710 258015817131958378 181341918314040042 257339642094487670) (.seq (.w4 114636600582930446 293517143745298662 270716171789343966 128707811175107422) (.w4 46522555440631366 178249464451632446 197108442613486542 124487782658805414)))))) (.seq (.seq (.seq (.seq (.w4 295205800353535326 126601189881316651 185845530609257202 183312264409057898) (.w4 183176973070437570 87892475150896651 137012267819536150 194288241313811710)) (.seq (.w4 140812171409430510 256643346486464306 118295354499860946 126452682945134802) (.w4 353160135770258 118861761944290354 93810295747714422 84093658019334926))) (.seq (.seq (.w4 55241145711003174 180923987714180650 178810485962511686 291965350711333838) (.w4 183456910448856254 118576808045779442 250834885134325086 22591371329340950)) (.seq (.w4 291968172638543014 285384236786849226 82967964267648825 98871824457074222) (.w4 258042212825897822 128431567583780394 39337427423664618 17527351369598090)))) (.seq (.seq (.seq (.w4 5278839117120754 492604831892522 8092661138391042 110690535220904154) (.w4 128708347965147602 180077509858233806 180923914677191978 114780331829564370)) (.seq (.w4 197390346985611462 292246868778356390 279724920388554194 55383558277499498) (.w4 55522624982156846 194854014090282522 191617996798496642 180114231840935106))) (.seq (.seq (.w4 265369405780332473 99574635874423970 55663366805982262 54959683618801182) (.w4 141796526537250210 183316593867297730 68896590667519462 12033070298863079)) (.seq (.w4 23299761651646694 15834193665134118 94790613380957942 110275512455728162) (.seq (.w4 55664444839496610 106752299103880742 253823064670407418 1621442709495006) (.w4 128712338091481534 68897020066336206 178108786967644598 295205791903323082))))))) (.seq (.seq (.seq (.seq (.seq (.w4 196405150207645130 292808371225696754 180112599731740786 46553105690332685) (.w4 20345172076724389 4580945713761478 215546552440657582 126313113437406382)) (.seq (.w4 178530956556439038 30754802772153286 47780534103115126 6966546510970890) (.w4 192464049426726930 49228380591821802 111395223125827657 107178905371217242))) (.seq (.seq (.w4 7953087661149034 30756675306192906 291965363632674142 42117195665839082) (.w4 139260704689947090 496251362542798 107177530887441442 217659246754990954)) (.seq (.w4 49191911973130114 180642010340987926 55102083375112298 191622588170044954) (.w4 118856315922616254 30751190868591991 49196623565229582 93810295747714422)))) (.seq (.seq (.seq (.w4 55663366816598798 54959683618801182 124487804120274338 177966881311888710) (.w4 183316568189640810 131946985450706374 26638369915740290 129839131267105406)) (.seq (.w4 111818303445864374 300410781093530970 278170766121701018 197390342794972478) (.w4 55101920077614546 55664715601217050 55383064436606506 141798867297437218))) (.seq (.seq (.w4 196261934523028418 137011971616348658 295446242530496442 295515179884942738) (.w4 4579889151935669 16397556198612418 140389825878757286 295197820548353214)) (.seq (.w4 352000512820426 179375802445530162 118858252955623538 55522637908484062) (.seq (.w4 177966881383323042 131946985450704066 31877661740665643 136871487492132298) (.w4 5814590242362326 140670901359542850 42406118171415510 268034686339847174)))))) (.seq (.seq (.seq (.seq (.w4 114780370333409486 352000527369066 38069509933958194 180923515395839010) (.w4 21181809246835662 284501453348340470 141515820296507270 37788026368230158)) (.seq (.w4 180923515395839010 69878483456332750 914933380746474 35958610991715330) (.w4 136730230210763214 254811023152451366 105773076853890882 239468171590045018))) (.seq (.seq (.w4 88461695587257370 36803009977715498 37789177412386834 180923914677195810) (.w4 114776865791087574 292246868688576710 104641228215879806 54959670784886646)) (.seq (.w4 287043060470713282 292806038939699982 55383064436606706 141798867297437218) (.seq (.w4 196261934523028418 291963946295564786 20337964099145170 290138245836899210) (.w4 239468064119787386 194434782379843338 281548045091539818 284364358179685242))))) (.seq (.seq (.seq (.w4 100561181132001150 185847480746313458 99575005061652446 55383395038596150) (.w4 55522624982156846 191619611757708826 180642010340986050 295205791900700606)) (.seq (.w4 196405150207514058 292808371225696754 100595918972720106 110134929495231521) (.w4 76633235350817378 22447995803502714 85505859281191218 118290226301044462))) (.seq (.seq (.w4 267617868210053118 212250869039466 4574116552572930 180926719332519098) (.w4 196261930225701838 182751427695023194 128001684288771150 110557558581040582)) (.seq (.w4 249465133063539550 197106492698331602 131946985505754698 292250403429618634) (.seq (.w4 12737110084722579 4996182984295466 114634573362561162 216667667800198454) (.w4 55101911480600918 268181492523533838 201820878 0))))))))
def a6 : List (Nat × Nat) := [(1920,22107777160700817440656060488100533573854316576787),(898,958233599900531404113663197203),(2027,386603143096499069576990583281742979948556),(330,5760833259011226666756143579398163),(884,6457063026925718732819),(2099,326689849739716989095368846857606686466063),(2134,5679698685763933372590509890207763),(2083,5679688779823110758854227453542419),(714,4543735173089541672695593139699731),(85,6085148765113960323591916839346188),(2020,42041723977110718494434914590230052883),(1539,23819947666544236923064353180461143905401317034519881130824399014140758336573689853110159405957423055624465695529505027001398667739574444044)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 116319588014563217 110556910184766686 191619611687324510 178390206232333506) (.w4 196261930223079358 183176973058381282 182893943248720874 196121596324549982)) (.seq (.w4 88462520397401766 249501292664262218 194012131738589053 37796195392880650) (.w4 180923575621327434 192463989368624078 268071369490105194 251998317716249673))) (.seq (.seq (.w4 183172609287981710 24564912072398278 53698458043883678 26670400460855771) (.w4 178110397727178914 292813254540334090 53692453741593042 62419685517335003)) (.seq (.w4 194150975323049510 180777443406315642 183316568085302462 292808272353234386) (.w4 53700485082587242 180923485368419178 29767286604759786 1337996169379846)))) (.seq (.seq (.seq (.w4 493425210884114 16397118033822926 295205800574518410 196121596528234046) (.w4 256814625498533542 204148692626511521 126741553590636070 255932804125362518)) (.seq (.w4 203443884226185830 141798527920575814 183178849895781314 124486335152854474) (.w4 291968855392455122 257096100473278014 203859065798729313 67633328917776142))) (.seq (.seq (.w4 178104264437864802 183316568186621134 16399433096826534 21220069807431878) (.w4 918661363862677 62560744908854954 194150008928803978 1760324752051734)) (.seq (.w4 71854324079858690 114776930217297430 292808272353234386 30752780014395498) (.seq (.w4 26253062924868050 1337996169248770 493425210884114 16397118033822926) (.w4 295205800574518410 196121596528234046 256814625498533542 84097755542916645)))))) (.seq (.seq (.seq (.seq (.w4 93666298257408122 256779161969034246 26248531569476370 43276779817336846) (.w4 232575157030421718 268035794297364794 249461112987780598 251572188211382738)) (.seq (.w4 100560841821457990 291965363571201046 196123284492979390 292808371225696754) (.w4 98413758676279410 97045492743212050 41593874310958666 114918006950528910))) (.seq (.seq (.w4 195104338826301374 1062645896779682 5840788413027330 81279689863529470) (.w4 141374455726153782 66499586388331866 636653961808922 38072628323483658)) (.seq (.w4 181344576761037874 118861761833666322 105907822850413730 67205507262647054) (.w4 55382939769308758 55241145709954606 194852729863341610 178530956618175510)))) (.seq (.seq (.seq (.w4 177966881371000002 229194515384437966 270292219817429430 196123683820607986) (.w4 291965909095748702 43143086347553031 351846049191314 236791977391496234)) (.seq (.w4 179375372948411426 16790172871234910 127160209829855882 235806192430286574) (.w4 918291925372314 42432483971892422 178532730299294010 114780331770844126))) (.seq (.seq (.w4 128283447083336554 5278980817067051 122512011745099950 253680948525210502) (.w4 260016377463246058 291826971111000546 54819152299887090 178108739846083590)) (.seq (.w4 87471928974971850 86205094138677130 196264021920124478 122478701109908566) (.seq (.w4 8514646081216330 10775551299485818 30754643971998858 236829923430046702) (.w4 11892470283043177 915053541136786 247911613440265758 40187779257536066))))))) (.seq (.seq (.seq (.seq (.seq (.w4 260016377462853158 255230156077079318 89440570156195942 203438897769154078) (.w4 191615991009451462 141798459259948226 117311828444255170 110838449397107126)) (.seq (.w4 183317581646465426 62320433049572810 74382496443729993 1763090589098086) (.w4 110833402805292214 182612472570777162 67914086644779270 291966914041022902))) (.seq (.seq (.w4 183316568189635774 233700593223537758 292250330372183126 5137056931352018) (.w4 194147839781699594 181348897490011186 32586601971523298 139686138372497562)) (.seq (.w4 114776865793314710 55101920166352326 99580532707886618 191620036829709870) (.w4 233698106420563902 116322709453771862 114772321553681718 31880783130234174)))) (.seq (.seq (.seq (.w4 193726052518399634 32589372209436046 5138041486771050 192464049426464778) (.w4 131278336302978026 15552229069095669 136449270722268606 37788026386452114)) (.seq (.w4 178390287850083362 70158450889954282 15552229051793986 139404470208234362) (.w4 290134337431080738 119565582459674338 109289967696285018 88456649004752326))) (.seq (.seq (.w4 185847480531361946 99575005061652446 55383395038596150 55522624982156846) (.w4 114918007021569562 295205791900700606 196123284401624522 183176973071488462)) (.seq (.w4 124491227222576806 71679528561610066 15981236259063310 131278877407251690) (.seq (.w4 194147375928377473 180923575609918514 192463989368624078 194147503825847146) (.w4 212233666102278 233554778928906254 114775581456663650 17346783454626666)))))) (.seq (.seq (.seq (.seq (.w4 43840236601804146 86343065552225014 71708020312837374 110973173987608646) (.w4 126877201794014054 131238594908717106 178953164720900958 292246984744701118)) (.seq (.w4 128006327139241426 127580154667144646 128707132722187050 131281802445791386) (.w4 127158225602807577 117023949683105378 20202050863956666 122518960850673822))) (.seq (.seq (.w4 196261947403076490 88457310437184602 35967338457140810 26534606481984694) (.w4 204287952623698706 39906175415948686 245517048829904358 178385705109230570)) (.seq (.w4 43558271974575294 292249072073513370 128004750835649322 127587542010893766) (.seq (.w4 116601555910631578 915612079817438 204147541596504226 204280745941737306) (.w4 44404054159065090 18507789345817494 35958443347088782 232576187997422598))))) (.seq (.seq (.seq (.w4 39906570534460866 32583428063432254 128710306497365478 293652675844971502) (.w4 178953151891313686 115339884465820622 196126698823950442 292246868778356390)) (.seq (.w4 257908011468426026 118574974019505246 203437948592364707 98307882298574718) (.w4 217231923411356418 4577466803356854 114774941645607958 68052169997489238))) (.seq (.seq (.w4 97044483377136490 291961188937436734 114917590360331590 5879301280012319) (.w4 232288613994928482 232327844349940694 23861259905204701 232294562679688430)) (.seq (.w4 42433639262787246 71685152900166 38070635209228306 178531038306698290) (.seq (.w4 119982211536851934 179377421516477790 47922469863620802 16403405669336442) (.w4 1506488419810 0 0 0))))))))
def a7 : List (Nat × Nat) := [(1904,39879132048305296520430767437598842897),(1281,1342004080941405061526706184349),(1628,68009493660599183188394003),(714,6456918911737642876947),(209,24909575043649199715071968267775998004833927931989894539362316),(968,174242186102086179829130267708731898863628),(206,2497961153917020751581543732796127165903151116),(2086,67706930236313058547073043),(1832,5172638443557058456289305251045533),(1543,1667545984040890667995856060779660532480260754627472007180),(41,84628054252200188107210772),(350,1471290015044133633182311581551217258062374218668823437329)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 49369118080173433 212303315102538297 178108722535531070 26635741172929486) (.w4 255798676772422278 126735278762167382 9218573932365958 70375186964006)) (.seq (.w4 42996619206787190 49335527222871234 114495446484323862 27655996678281246) (.w4 16397534677106702 257905362310994754 192459453866641874 128004639286824522))) (.seq (.seq (.w4 293652388002076066 178388273509635094 177966881373230094 295200384643042510) (.w4 292808371237753942 119982507993666538 193732279419112234 120263815196122994)) (.seq (.w4 102248953063481410 197106492498976482 54959670779909610 37788026388677534) (.w4 180923515395839010 99580532707890126 191620036829709870 233698106420563902)))) (.seq (.seq (.seq (.w4 194015270273651798 29911017734479686 139682912853235038 287037734783225750) (.w4 194852747044391694 114917590360331590 35924157827586546 140670901360198538)) (.seq (.w4 194015223132163974 283275253085314930 34556291262911205 169804072784302846) (.w4 166427189000344258 163612344741335658 160375279426671118 157419727744734526))) (.seq (.seq (.w4 153901161682899298 150804838151688450 148552965321199786 9359835638206854) (.w4 172052702672913386 37652554502701062 181345285461836850 180783177188840246)) (.seq (.w4 166146117749249506 175575353382605834 176842738104210322 183456790167360534) (.seq (.w4 147708514592689414 146019613218771034 144752941493719086 143345519333150726) (.w4 142219576475324382 190914734594396102 147567742799908818 120263377298199502)))))) (.seq (.seq (.seq (.seq (.w4 290133890701003810 67204180137677042 115338170669008626 105908608784206782) (.w4 185847124092327374 93807130433492426 291962588966749734 102810412479614006)) (.seq (.w4 292244463597454162 99580532872126594 191620036829709870 233698106420563902) (.w4 81598020047803478 35959757601834013 194429813010142834 139260700388169114))) (.seq (.seq (.w4 139125649535995322 105767892818790670 109004519995411782 102814973783383494) (.w4 185847480531354450 99575005061652446 55383395038596150 55522624982156846)) (.seq (.w4 191619611757708826 180642010340986050 196267436371152830 233700593223537754) (.w4 179378864711210070 87471417882910834 270679369451905178 119277398749416286)))) (.seq (.seq (.seq (.w4 101971906032208735 85922429272787018 15833463626861718 182893939008408810) (.w4 918531464597054 118432625928636102 89581376345283582 55382110971037690)) (.seq (.w4 76215558500451862 74663524696524654 37086598122636294 635665977252970) (.w4 114490000504720918 101965197263708474 39900690972738698 30752135585926718))) (.seq (.seq (.w4 182892272624799306 114918007023014982 114774941645213630 183316568085307590) (.w4 292250330372183494 87471417878711498 124491218633426826 20759108266268111)) (.seq (.w4 249034987812357162 114634341431706266 291826378410761438 95070915783498746) (.seq (.w4 55664423384975890 62560732256470550 255793389507513090 192461476809873378) (.w4 128008603421705086 93385270025456466 67911831868736670 119987670381431222))))))) (.seq (.seq (.seq (.seq (.seq (.w4 179373727914724138 114918007008600178 178249490219471814 177966881373230030) (.w4 295200384643042510 292808371237753942 31879104958603379 239466745673090910)) (.seq (.w4 53129499492032682 67203089247440546 114773193679375414 107180507542003910) (.w4 55241154336461986 27515302290199642 32441144264949986 118858343016890386))) (.seq (.seq (.w4 192463959365456874 32583844735684270 99580532859408062 132933689596511790) (.w4 54959670779912322 141798867234264482 132086172345242562 281584556529361010)) (.seq (.w4 281548019175853089 54959670784887638 287037378390203846 185845547789650702) (.w4 194852738454194794 177966881383321114 233700588852941914 292245451289334870)))) (.seq (.seq (.seq (.w4 87049943224787074 37788026368237766 99580532707890210 191620036829709870) (.w4 233698106420563902 183173872088321562 132228743843746838 32619939640844402)) (.seq (.w4 254849506104122441 32582637730465629 132512525174507962 132226390158810946) (.w4 58062458198888106 114777406841882142 268181273566060742 183312264409057898))) (.seq (.seq (.w4 118861744719339626 55522637908484062 177966881383323042 131946985450704066) (.w4 216075822425509402 256216405163049006 352086648751262 185847480641979442)) (.seq (.w4 98589649369636830 55241145711003174 192463989312914986 132226901260440994) (.seq (.w4 233703535365656090 183175830597080518 191619611851165350 178390223353353170) (.w4 295240976272789438 135041745638067825 191614779760381710 131982045230075074)))))) (.seq (.seq (.seq (.seq (.w4 135185038644942909 205407006464872190 251850558100144454 192182501566649298) (.w4 91553376434852834 194852729863998366 114917590360331590 291961682759060738)) (.seq (.w4 27514842580844546 216983175870873826 216947527764872977 216990932663345350) (.w4 136170201063430205 178109800649400086 91555201630409674 194852729863998366))) (.seq (.seq (.w4 114917590360331590 33041735342129479 11471709673292798 192745455816872970) (.w4 291961682952131946 37788026392347670 78045665562630167 280001388667669058)) (.seq (.w4 120268758750793074 36809474007303170 179092038117556234 119284030254683494) (.w4 194852729863998366 114917590360331590 121535748413102103 292563519373907286)))) (.seq (.seq (.seq (.w4 117449138645704365 54959670779909090 177966881383323042 27239813503093954) (.w4 52569478644170754 178390227707827222 87894137217291238 214420072723619946)) (.seq (.w4 78042027767437606 121953339490897646 280988002666747966 292528871858839494) (.w4 178109912462724402 295202347280569290 104639982647840062 191620036829185566))) (.seq (.seq (.w4 87894068484444094 226561081843452362 183594817575917673 274089078401076066) (.w4 139967145426227038 91555201630410070 191620036829185566 140002123548004286)) (.seq (.w4 57212170639318429 291965354987429870 192886622742975830 194852729863997302) (.seq (.w4 114917590360331590 78041018259510731 190775294133870382 183735593772064042) (.w4 192323247644546070 54959670767715994 177966881383323042 190804869171580098))))))))
def a8 : List (Nat × Nat) := [(999,3925268754930758753537198426059597206027239443),(2012,179609784459543121191791304668838268400127682489352211),(727,77077913236405778617065635),(724,5111761492094721542387281032273937),(1810,14081187079255138593581759055088399465092574747719797748838530497968750718),(2097,39585505869843),(937,5131910196314968460739336357519379),(81,40047496543374472909640100733838843920),(234,105181121517887267174711324),(1541,265664553967622041970000492965710915268732564671717392),(2078,4746593931447158448669548165095440),(1996,7180569749361065108227961752018960),(1459,189334524720627207015161712817140853848492649354600467),(1609,180358073197588949391259893466207112118254464789536784),(994,4888615364514134491879472864845840),(1394,46527868423275262223303835613908852752),(1355,26767039303503956574150906178895980009212589360106823391272976)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 196689060437623865 190807978993321570 190776797532982649 118436585836448610) (.w4 634441838035970 275916999154794506 139969318601561058 292493675852013766)) (.seq (.w4 190810714728760922 207239737727195789 58759703326820242 224273230214794346) (.w4 75653531915586366 218919982855428158 119280461123097554 76492639595464206))) (.seq (.seq (.w4 194852729863998366 114917590360331590 224303501003527638 215402430508243005) (.w4 196262054789060838 114918007005840854 193165787083903942 139967072333665250)) (.seq (.w4 219873986559156422 196545505283738314 121113153694008926 178106798532925358) (.w4 117450865150727114 78045428073075682 280988002784578954 216955258693817646)))) (.seq (.seq (.seq (.w4 139963782418077990 194852729863997082 177966881311888710 224304012326019178) (.w4 102534035668278829 210615401608972458 187958594457112118 182753210113791186)) (.seq (.w4 220014307270792410 92397290254309674 192180770658389934 54959670767719394) (.w4 177966881383323042 292391058285104322 117451298923548506 114069394367648738))) (.seq (.seq (.w4 194852729863998366 114917590360331590 90571289142796407 183598051660338390) (.w4 229332740361330811 212733640941969350 59467054342542290 194852729863997994)) (.seq (.w4 114917590360331590 217509799010802039 229340170569057330 178809798674159694) (.seq (.w4 104643788047455198 191620036829185566 102530767273398206 218357179116194371) (.w4 121391686662428778 292388130066077674 178249464364992106 55101520678425570)))))) (.seq (.seq (.seq (.seq (.w4 141798867297437210 11471709578269634 292420978020260138 24145213099546933) (.w4 220331669935560606 78045618200713278 59467054342542290 54959670779906174)) (.seq (.w4 177966881383323042 218326028629642434 229338310835508326 292388121500783918) (.w4 11477022394751206 191619521578078090 291965359335083202 119284030241838422))) (.seq (.seq (.w4 18513922663157643 115617983430596950 72558595601269814 178953435303447386) (.w4 55101920070536510 55522637881214490 177966881383323042 138277672663059650)) (.seq (.w4 11507645641593826 295620505234506249 111820188681444386 188101720013479626) (.w4 134337920584188230 135182452987725270 138283024328101758 179092038261348898)))) (.seq (.seq (.seq (.w4 119284030254158822 99573450247441310 191620036829709870 117167466062352318) (.w4 291961682759322050 277044711709376839 54959670767719638 177966881383323042)) (.seq (.w4 214386835025104066 213572551197267662 101264722540042378 218358519014297326) (.w4 178108898679004866 192323247645201354 55101920100683070 141798867297437210))) (.seq (.seq (.w4 87894137145201602 52574361864178122 18513922662504143 115617983430596950) (.w4 72558608486171702 76494465072567494 70300052669533086 191620036829709870)) (.seq (.w4 134055964664991678 18334153550399634 253406869405631910 240875623800832550) (.seq (.w4 130536376333572158 138841653408501482 117447038394112498 295202751065035746) (.w4 54959670779907390 177966881383323042 88174718770810050 102533262755563114))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183741245894334159 114918007038742302 177966881370870726 138423774695820099) (.w4 192177390483478222 291961682952131554 183741245894328647 11474368185438126)) (.seq (.w4 291963426612381290 139972441030071638 70585814029730119 74102232612145074) (.w4 233983923550093766 72552496747580602 115200332342036626 229059039094705350))) (.seq (.seq (.w4 36803010002747590 37789177412386834 196969418802140682 178531222838381402) (.w4 141798536571587778 192886622742975426 55101061075504318 54537673021785626)) (.seq (.w4 54678187199890954 138278840863495266 102289978535121890 232993340974632677) (.w4 6404387007176686 227221162428534362 299138289686094126 178812500261801638)))) (.seq (.seq (.seq (.w4 193171112843482078 74807861492650982 279999743565826086 54678187199897350) (.w4 76496904518176010 188101724174353950 179092673908644386 55664715608823126)) (.seq (.w4 141798867297437226 298541827158512578 79593889522057658 55101009645735414) (.w4 141798867297437210 179092673844548546 295200466236282198 260294472312326359))) (.seq (.seq (.w4 195558513416798786 86625863319488386 135187486541418218 192323247644677078) (.w4 73396560899544426 54537612887393822 95777463792109066 203022736920480970)) (.seq (.w4 114918024186761050 177966881383324194 248051801146951435 62559748536339426) (.seq (.w4 111820188737539274 76076010762870474 64250303690904594 55101920087967870) (.w4 101264207282636314 188101724308313630 55522637908481126 114918354821649826)))))) (.seq (.seq (.seq (.seq (.w4 177966881383324194 295202746769936218 115202744989093050 33707768988238762) (.w4 4996350488018966 116321890154778242 180782812194736242 139544722429645794)) (.seq (.w4 280000353425626454 191620037052927242 76107303834685374 125757693642481617) (.w4 260297756842366294 20199925020295882 255090951883131118 243267306375941226))) (.seq (.seq (.w4 107032773376280958 130683887011302650 203298851791636638 198935362586347622) (.w4 102251525703013918 183597660688288574 138283024328101758 291965367925545506)) (.seq (.w4 192886193246246230 84092983666876614 54959670750809110 99573433067047866) (.seq (.w4 191620036829709870 102284476668776382 116323517775415401 5137006627987026) (.w4 276339211584733286 178249464457404098 193165787096878286 114780430627181538))))) (.seq (.seq (.seq (.w4 194852729863997566 114917590360331590 76106925983729250 253398416893084981) (.w4 134475436793201154 115619259291473870 177964862667036886 178249490218816470)) (.seq (.w4 54539416902241546 55101920070534666 18686030646019610 80472124579979205) (.w4 232713575219662569 18650073118738670 91837874925013822 295202751065035878))) (.seq (.seq (.w4 194852729863997782 114917590360331590 18685223280903778 227221501730947845) (.w4 135041689581584950 73823480688085402 180926410228829822 178390227707827526)) (.seq (.w4 114777290993505250 188664352007194702 274931171101147907 123498990739201254) (.seq (.w4 66080371866927810 96055245124601694 197669214875747074 178530956712286910) (.w4 76494465085541582 55100777635449490 55522637908477466 6033406363326))))))))
def a9 : List (Nat × Nat) := [(1355,4746593931447158525230741830393872),(1496,4888494042763396020501636224016400),(2078,628881363369650184211495490413754397630537),(656,22016176792623934262668228143411067432849608548371),(2077,2832522709637379501221351964860527680793239568),(1629,180358986803346089963024136655103715000307458427437075),(994,5152328794133390077273867160805392),(1968,596758130965331025475870507027),(720,4888573279690733522337589256257555),(81,345766932328781677395184566003766877487123),(2036,386259357551526021910570885137),(565,510078446986059037274785603601),(726,22016366376183536304078139341754906998320836796433),(540,40047760251842055511445978217925730321),(571,38884117736636468707159686677878956049),(132,180356520497052767967890599392558466215920120650424337),(1404,167165241497585561081283083949698037208550835854785579312165086342720807221176063097671812431794978254594652646826001)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141798966084306449 101404489426736066 191620754204329570 114919291238943434) (.w4 43425406270414954 227362024579465410 66078314629629622 129135014368053086)) (.seq (.w4 116321889987530366 138844204584736242 274087862759660018 196541657076795506) (.w4 178390201937890138 193168067817442510 193027351711126498 54959670745047238))) (.seq (.seq (.w4 194852721273800382 114917590360331590 76074219739188059 102250048174624686) (.w4 192180547368452422 11509561292952546 2886121645742585 4856557895752046)) (.seq (.w4 21884681587195966 22735742366456122 117166641316695810 178953173365625878) (.w4 291963439484965834 192323247645201750 102282573939417286 125750850726468425)))) (.seq (.seq (.seq (.w4 229059039189861286 21745065091340326 37789177412386834 118858819979777550) (.w4 141798480735442126 192185950366274498 90288985212521738 32862944624280083)) (.seq (.w4 192182497271418358 26676400516667703 263250315966618930 48906545650795750) (.w4 4996341898084366 116038533765340754 179234699882206230 197704648333661530))) (.seq (.seq (.w4 2181579505474041 24840860543549442 197669790339632898 178953173368245470) (.w4 179234656945378254 117453978976851290 262968613543641859 27663336770052122)) (.seq (.w4 493725863576806 5278392400281606 130678702869905550 116321889987533966) (.seq (.w4 191619611601475682 192182471467406346 280000894649439206 26635397801118986) (.w4 9507805808105518 44129236345225990 352580353327354 130678702865580034)))))) (.seq (.seq (.seq (.seq (.w4 3448169399782622 75509212364998814 27095464985690194 199219985914727626) (.w4 102246354548495834 139690502201214422 180925224742362806 180501272852763590)) (.seq (.w4 117451299082276046 192323247645201778 54821523334305134 55100498436359698) (.w4 55522637908477466 177966881383323042 102281319813811394 37794653495689833))) (.seq (.seq (.w4 187118945668894462 179092038249026522 131100069465457171 91837874919902954) (.w4 119280890620875878 191620036829185566 101404867366555582 243168105582364258)) (.seq (.w4 80716190181689317 133353003027204242 19351986738498998 188242143959649526) (.w4 288445581948420630 134058803669571646 18655136980733694 179232767062641098)))) (.seq (.seq (.seq (.w4 106329644272915802 105907401726952974 191620036829709870 119982215829458878) (.w4 101402943238641106 81038518997026402 262968811091067229 44129236361086054)) (.seq (.w4 71861253505386 2885223741063174 116038533765338610 178390206232335382) (.w4 192185950366274570 119987717695935462 101550079155471810 135573369014259006))) (.seq (.seq (.w4 57494358743515842 183739454961554402 230148398641253570 197669339527056634) (.w4 218362195502106862 54959670760772710 177966881383323042 101402943167204546)) (.seq (.w4 76077522532501090 102254793994733822 265646241130844042 60454179470117138) (.seq (.w4 66078555095767718 197667711615960926 178674610225349294 115339802825395394) (.w4 295202347280572522 278737735252542914 3736533503378342 492647785759758))))))) (.seq (.seq (.seq (.seq (.seq (.w4 217516722498240514 216810221855638150 97187604574701714 218641299710088430) (.w4 274094240986372158 178108812769560690 178390206233121754 192323247657389262)) (.seq (.w4 67204485134748862 106330056574174750 54819105043449358 141798867297437202) (.w4 196540252635075522 102247539878726498 11514199857632226 141235676902398013))) (.seq (.seq (.w4 102247539794972526 179097363948836166 271836774914695366 187821821176384202) (.w4 187538417857795146 102529014846526686 87894661142846415 192323247750319362)) (.seq (.w4 97182089888172143 257340827730642454 52573094913181806 91837209127226210) (.w4 127586210568016994 187538439281380918 139966552638035146 179094318981909698)))) (.seq (.seq (.seq (.w4 68617665740382406 67204820177716826 191620036829185566 102284476668776382) (.w4 273105084110807081 184859844153770130 119278648686354082 104640605534097242)) (.seq (.w4 191620036829185566 121530328201367486 117447811416132442 220503889591083114) (.w4 188101720013479625 77901839894124666 179092673908644386 99573450247441310))) (.seq (.seq (.w4 128006692093101614 177966881383322966 32870708845317314 5138015943458950) (.w4 179094348777063446 248020363151480166 35962265938233698 774294591446594)) (.seq (.w4 299137683975766022 64252545499995730 194852729863997478 177966881383321142) (.seq (.w4 6693807526186178 118861719005631850 187532714006093474 117453875969723774) (.w4 36522930878979219 32862923143053902 63508142900581338 11473942912502154)))))) (.seq (.seq (.seq (.seq (.w4 72416844555818110 115905175130016582 188101848902867702 275917931237934394) (.w4 352047767035886 220469534016869586 87471989177259378 138280189646543394)) (.seq (.w4 104640656966751202 55664715385079326 141798867297437226 102249494101431234) (.w4 291963503815888438 6412331617457494 266768010172891138 67208878862696530))) (.seq (.seq (.w4 139687903626069534 178106798532922934 115339802825397194 192886622742975830) (.w4 77907109795799238 294637635412791178 266804848218545858 91837875054907305)) (.seq (.w4 55101920110384230 141798867297437210 121358311481217986 263504755378692278) (.seq (.w4 200205487596705578 91837874907187102 196688781361484902 104640137266529806) (.w4 54959670753691750 177966881383323042 57494392949378242 118437010159405494))))) (.seq (.seq (.seq (.w4 68336367834304002 782626800469030 4996350494048262 115340095005458442) (.w4 76496711353311338 54959670750807926 177966881383323042 192185404904901826)) (.seq (.w4 210162365259387874 280845508561536918 37365998833173506 211129854918878) (.w4 2885223741718622 178249464391210554 57497150425337038 55100966579144830))) (.seq (.seq (.w4 141798867297437210 76076977011889090 291962589024689566 200243270418240854) (.w4 11473955802388385 263535085212206398 131100069423811470 242849199847052858)) (.seq (.w4 196684280132471346 104641060684498446 115900450616838246 54959670753696298) (.seq (.w4 177966881383323042 76076976958409922 291962589024689566 200243270418240854) (.w4 1478489060873941 235807747062957750 299139444968982358 256347362))))))))
def a10 : List (Nat × Nat) := [(1613,510078448978577641803113570323),(192,21595669882989953083319481284080575358883954419585780667260942),(132,2687559696245393090972319815310208684658270227),(1779,596749668410671644835570769966),(539,260004808496354497552105597469045511315473),(994,628946386002611093417220112403),(726,4178671612705123097981902759534611),(1332,713269062371152930422082942261280003727374),(81,253191351172714062615906220647670819823635),(1566,628946386002674143812003299347),(1725,40047821165924767629545474566227197971),(2093,328066599624265070373491500177293203103760),(1895,328066599543135431958884818481504197959696),(1422,328069424294633058132265098316319794921491),(1955,132382124131501094451771371139196663440833156606037312920667135235348735244728421921514403004813105488558879792062481)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 179091973824257677 76499734912245958 54959670750807926 194852721273800382) (.w4 114917590360331590 125610117689679503 216810221876478278 112383121693281918)) (.seq (.w4 218643039087037786 115340481515821118 102533258261237054 235668461219154846) (.w4 194852729863997566 114917590360331590 266770230862612066 192185950340320522))) (.seq (.seq (.w4 218325139750851554 200203318597194854 114918007088547954 87477357873532170) (.w4 200240989895724938 222016190437203501 187256964304672618 57494393063281882)) (.seq (.w4 87470726482564566 179097363948834698 217510794479640774 209917327710686978) (.w4 178953173253031826 235386969168352266 62985491513676898 93803213224871798)))) (.seq (.seq (.seq (.w4 128006692092839462 177966881383322966 114630771311086786 77901908524211342) (.w4 33847578583834606 21745065088188562 37789177412386834 226242816380048910)) (.seq (.w4 178109010373318110 193171112784761802 276621137712321894 54678187199892746) (.w4 295202746722358690 114917590360331590 7678553503729831 131948329557884990))) (.seq (.seq (.w4 178812427287204886 179093897969210334 63511819405038566 125751013930502558) (.w4 135181898818457254 203161241076703542 73396934551869050 188101732764288542)) (.seq (.w4 194852747044391694 95775569583346790 114917624716793482 177966881383324194) (.seq (.w4 26640770709261878 125752718996603450 62700576202491794 191758442225011138) (.w4 271979184244196354 116321885692436030 52571338332900558 67205735100653238)))))) (.seq (.seq (.seq (.seq (.w4 128006692092577310 177966881383322966 2225525404536002 291544345000477293) (.w4 218782625559547774 178953173312929854 55101061263466602 188101732902176282)) (.seq (.w4 235387033685264550 194852747044391694 177966881383321142 179092673908640962) (.w4 275880729469195606 775205130410346 2885223741718534 16404226247167162))) (.seq (.seq (.w4 77905099671669950 52567129136761722 139690502287594914 114918006959316662) (.w4 177966881370870726 117451299082276046 191722021980545222 224550345718038974)) (.seq (.w4 122095404046818614 262690235127238022 90571357748009610 95217820835583074) (.w4 194852729863997994 114917590360331590 208052093195850966 230037127688162550)))) (.seq (.seq (.seq (.w4 134053224499973718 118434112077235890 68188410505921450 227363016781008070) (.w4 138419475307369922 178108744185220474 180782812254114782 179094348884151502)) (.seq (.w4 57497150425339226 55100777596657770 54538527722112538 141798867297437194) (.w4 36808563470963650 37788026392347406 18508141507969222 211391883182094))) (.seq (.seq (.w4 295200509182149678 120970526405591307 121108326226533314 90571357748009610) (.w4 91555197392589922 191620036829185566 187676947728371646 353160148618094)) (.seq (.w4 218111549935518770 250024269289557629 121390239216375846 178953173208471606) (.seq (.w4 55101061172633706 141798867297437210 21747083826500546 275916999119668426) (.w4 292487972138454322 9362773284162102 295202347443096430 55101520639889290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 141798867297437210 129513960455082946 82124402591859250 216528729784650098) (.w4 24001366047654646 118439330489638858 36101848186948898 191763140919624702)) (.seq (.w4 178390287866200510 84096535724499050 54959670767717398 194852747044391202) (.w4 190352918525451886 218360722397664554 178106798520472678 239083239461819718))) (.seq (.seq (.w4 286193820794687141 179092454914070770 194852729863997518 218357934938197950) (.w4 236128168793150566 116750317254150425 25122455574220526 43566990779285522)) (.seq (.w4 87897663245721542 191762123012377914 180925246283776446 193027347508958158) (.w4 82262739179735382 274092205005932078 190634737087354198 178250538216394122)))) (.seq (.seq (.seq (.w4 140531813241000902 191617597407696958 126173063190321719 135601573015521730) (.w4 217510885650925458 6826436087062318 236091442692292622 213291385383096218)) (.seq (.w4 178812414407678014 192743510194328542 67211060652873066 191620036829185566) (.w4 274089765578543038 191726849560221014 178390287866200510 56232736792610258))) (.seq (.seq (.w4 77057608195967390 24847461818240678 74805559482978046 90144038527633186) (.w4 191620036828661262 121389590713012158 224972857767334882 275916943480786210)) (.seq (.w4 352988369978390 6825972196245518 66359806882939062 115338398320887542) (.seq (.w4 192886609928593514 54959670745041942 177966881383323042 52430179871296706) (.w4 87892474947604135 227368050373496574 291537722166805102 188520831449763690)))))) (.seq (.seq (.seq (.seq (.w4 138562721131205866 236094268622311198 193165722660049882 67211060652873066) (.w4 191620036829185566 274089765578543038 218326234859378006 236091378127803494)) (.seq (.w4 179091960951406858 9396604742475974 16404436706070433 279191495177737542) (.w4 279156985253531253 139796030557328710 257199342680085714 187501495034249362))) (.seq (.seq (.w4 114775396873078206 136164020476481143 137009566438693431 236095655905005462) (.w4 5137006626151566 275916999119667302 178249464457923890 295202347350166734)) (.seq (.w4 291962296911073162 275889181698624702 775205130410346 2885223741718534) (.seq (.w4 140526882740051086 185709625103685330 114918007011219518 177966881370870726) (.w4 295202746875055310 228917944142499006 211129889916122 275071509040529522))))) (.seq (.seq (.seq (.w4 138563262142422586 274090285233278750 178103577235889918 193168067652948938) (.w4 139972441042785250 9403137329923682 222154479713062417 50035671307322450)) (.seq (.w4 280145944412619466 39055681855488938 70375241745214 251147355827668494) (.w4 247488954380786674 37794941515144198 178525707998527782 180782812253983706))) (.seq (.seq (.w4 193168067817442510 193027347416159206 120544465708455130 191758717143813682) (.w4 180923485426751306 127580137483862462 220891123916636431 9499791241581902)) (.seq (.w4 35959530015755558 15698082098253350 192745434342168394 291961674270446954) (.seq (.w4 128287956739101914 91975842262353366 295202347290266978 91411921496741195) (.w4 54537475586726762 74562519966091350 0 0))))))))
def a11 : List (Nat × Nat) := [(994,76775681885075007483412499),(553,628941247403794944589683752979),(1698,314470924826408104274549800979),(925,713271722449895725476486839941810077442062),(1677,72543076313192737164910609),(937,2832521350169751083010156762195621231882035217),(66,628941246887209542185325428755),(1362,21925022525211484035108297699633778879744838885392),(529,852705408865218817526289047218373963963665215343439911858988187746348)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 126877948918827077 114918006959838538 182612889228611518 120544465708454990) (.w4 191799021116919346 126737989036215829 222157696713296246 54537497102190226)) (.seq (.w4 32864885971946958 217510885680811558 21885523434740018 191763724909347010) (.w4 178953173312014902 57497150425337038 127865611075133546 251569864880362466))) (.seq (.seq (.w4 228917944198204970 211129889916122 257197848019402866 191758330445241914) (.w4 251572188302214614 77899954307534378 291963439484834758 77937655796667734)) (.seq (.w4 200304917063207769 114493496697489422 4722555087294082 68336118799343186) (.w4 633475470401518 275916999154794506 193167921627338206 276622202864211302)))) (.seq (.seq (.seq (.w4 54959670745040974 194852721273801222 114917590360331590 117449340313996670) (.w4 273071764927094890 255058500124745274 186691579086572658 183738393917462818)) (.seq (.w4 124379858528045730 71426459383305637 117449379075786794 179092673956746610) (.w4 55101512078788686 105625673348744730 128006692092053006 114917590360331590))) (.seq (.seq (.w4 73576386937294718 73535833987947661 228913512758712418 54959670736521342) (.w4 177966881383323042 128001031387679938 295202746875055370 32970002026534430)) (.seq (.w4 130675786616086618 116321881325510206 114630772500791394 180501268557662250) (.seq (.w4 192886609856107538 55101061263460790 117445719761028634 55664715509080170) (.w4 203019434213836330 114917624716793162 177966881383324194 73579530910633526)))))) (.seq (.seq (.seq (.seq (.w4 130676486742279949 62559838757788010 118290861947817462 287598154851878806) (.w4 291537722166805530 93103700629063722 67204996114222462 52285654160049954)) (.seq (.w4 276623796374934946 191621273847795546 115339802825395394 179094348884153686) (.w4 139972441042916710 191798922238429622 282497568781049977 241193107878775206))) (.seq (.seq (.w4 241155127280206413 73541318533385854 189931015119372906 37791552596805646) (.w4 118855950941620330 117450895249970374 76492579496727522 54959670767717398)) (.seq (.w4 194852712683604482 114917590360331590 43417761221413026 131101276361531486) (.w4 209495012325658522 91979213775509566 59463343491060838 191620036829185566)))) (.seq (.seq (.seq (.w4 68613032579764158 282784064561291370 188381365249837478 36944687064650990) (.w4 86914296114774030 62563519611473394 218637283830859614 238064593475278910)) (.seq (.w4 115336465680637550 192886609915483478 77900869257208006 108869357331088994) (.w4 194852729863997302 114917590360331590 21040909510941295 120686087897023126))) (.seq (.seq (.w4 265509301498743586 178953173313455018 55101791318643722 90428163629319706) (.w4 102953100002793646 114915863822538814 178249464483747142 62565008992998338)) (.seq (.w4 220192813551390046 352507327611842 275923862512276610 97181995336534894) (.seq (.w4 183734386835265598 121389796819145826 178249464504850410 139972441030069454) (.w4 291965771539613862 54959670745041450 177966881383323042 102956187061292226))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183735597893228606 122234750048346018 54959670767721070 141796526537250210) (.w4 179094318981911490 202141483839856838 8092785685497038 23295690247183346)) (.seq (.w4 260156741433888294 210053667287141910 59186279474077398 54818916106701410) (.w4 77763898395920502 183594860369348510 251572188302216546 187819892839222834))) (.seq (.seq (.w4 178812427289959022 179092038248502218 295202772552455514 196542279834079114) (.w4 291965771539617238 21040909510941295 130817091211690186 72833864400703114)) (.seq (.w4 222584844125014122 2893452899720334 36802962731368770 37788026363118186) (.w4 178106918709436066 178390206233121754 179094348953750734 87472620632741222)))) (.seq (.seq (.seq (.w4 291965771539613862 34096799618108606 220183922969214998 291403955657703506) (.w4 180501268557660610 192185950366274578 34167528119014370 7254889126629077)) (.seq (.w4 211602308533858 118290956360949310 224131058279583502 76915663853393846) (.w4 141095729461792398 192886609915220946 238066371516237990 54959670783838286))) (.seq (.seq (.w4 190212146630432162 139967720955647270 295202347350171246 191617597407696958) (.w4 83389686110721354 126180064005262498 220186147795174310 6826895736250158)) (.seq (.w4 291537795175356778 280706725284749398 178108898796834714 117308967996560330) (.seq (.w4 191756582450825654 89727413870600298 76493966944963754 191620036829185566) (.w4 192180547355742142 235779045028205538 11442118327731954 115901442811036990)))))) (.seq (.seq (.seq (.seq (.w4 73824807927482766 219348268453136522 188661569034849778 188102136488727786) (.w4 274094825101922146 295202347350166382 196686637970952074 114780331842012770)) (.seq (.w4 57071385912482414 99573450247440246 55383064315233838 141798867297437218) (.w4 141620240606892994 276761273848110390 3588962753249362 285626743386604566))) (.seq (.seq (.w4 235809288874429966 183735756926164646 138982579881320354 54959670745041774) (.w4 178106798532924834 141798536571720650 117451298917782466 295202768257487842)) (.seq (.w4 291965771539613862 2853077203225790 178110277309767766 192185950366274506) (.seq (.w4 34165620985503942 32862218597762045 85924160335847518 54819530391095694) (.w4 126877193148369018 128708348012331978 182612472570125294 191756582599986030))))) (.seq (.seq (.seq (.w4 178248300419549622 192745455757893738 66045339104384362 196969418791394586) (.w4 115340090555960298 90284776015988598 191620036828923414 77936891183304638)) (.seq (.w4 203302618477830453 77903940217542266 109003424627885658 54678187199897350) (.w4 55241154336464326 55102083290436706 99580309370766874 114918105676056110))) (.seq (.seq (.w4 177966881383324194 24562786074203238 79587378428715062 67207611907113402) (.w4 93809720100193822 128006692092839462 192182505823868002 141798867335192682)) (.seq (.w4 280000800160289730 27239813255892234 21612058537692902 115897671719783926) (.seq (.w4 110975763805182050 58056548427961306 188099220268844918 279997926734630530) (.w4 15592382959783806 0 0 0))))))))
def a12 : List (Nat × Nat) := [(66,510091749597788836174964596755),(1626,2920983929730745429826390833897486),(883,209004190006846800005463402049560465934803726336379973678718877740),(522,76767744551958948696944284220899074121),(1713,10304083120009173854581609969844243),(1349,319899822595011471839668204011272133787667),(617,10304083117893811924673040847831059),(1675,1025081455991826674766476189838),(242,2880416634644248966444231916937233),(994,9371954891971337912339),(553,347129723554640948970798978552465766596627),(1362,42373321049638414547992923706459799571),(110,6224263689127462657951494648250498702656141366591997978788556182441222412402685282175731033044522510017476615403864998244654891176976401)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 109004811845572233 287598210909806234 121532716217073854 279437613988648266) (.w4 117447102678370822 279717435342261302 183734485464320782 93809720131390806)) (.seq (.w4 128006692092839462 291965385067795554 177966881383324194 15595685708238018) (.w4 276479296491297933 109145592529879482 54678187199897350 279717435342261302))) (.seq (.seq (.w4 183734485464320782 93809720131390806 183597999993194022 177966881383324194) (.w4 138280434315234498 291963503862551522 63508267562898774 11473942906997130)) (.seq (.w4 130677105342090462 111536544985717098 203019532989956538 275637998152652002) (.w4 6686184163450530 192886622808244234 58056548321140406 109145592529489790)))) (.seq (.seq (.seq (.w4 90291626539027790 93809720099931670 88459114267608614 120121123547319350) (.w4 55522637908483854 191621273835607458 121532428440375230 128006211133838666)) (.seq (.w4 192185950368239498 73262990582718662 203020005452356254 15554990786680034) (.w4 279724286013541402 109989385923136106 54818941855270950 54678200052024878))) (.seq (.seq (.w4 183597660690515498 235387355675825570 177966881311888710 295202347280569686) (.w4 291964191020485974 109285913274909115 36803954976032222 138557210516586506)) (.seq (.w4 276347041575800670 187116218217990186 192180560243266574 192886609915481354) (.seq (.w4 57493963491975366 15554638798719698 55102083293319050 141798867297437210) (.w4 108973111858238402 10805268163138854 35115345522132197 274369131592614374)))))) (.seq (.seq (.seq (.seq (.w4 180926354402771970 180782816551048142 179235056470265038 138702685501461862) (.w4 69880102782735330 274371283354191974 136167168657001818 298160901256317986)) (.seq (.w4 196543568372113210 55383064362158206 188523730685068834 232996652367155042) (.w4 55522637908481494 10775401058210786 194852729863998518 114917590360331590))) (.seq (.seq (.w4 291962893911525842 16150101513014130 125610521304957253 244957719566681726) (.w4 186975450654251434 88462520292019534 76493971256575586 75613001314142762)) (.seq (.w4 77765500446116114 239468163166047558 16118104133535358 294358197322585190) (.w4 192180560291896942 196543568517731298 104640656960460246 55664908700157814)))) (.seq (.seq (.seq (.w4 55102083218081322 141798867297437210 97463856856634306 139972342161408442) (.w4 352966888430047 285630402701886418 107175224584248994 183597660846364734)) (.seq (.w4 180782816495996290 192745455827487950 109986675826562410 191620036829185566) (.w4 97464217692606398 273105087526051946 3588962752987218 37789065743238166))) (.seq (.seq (.w4 109291080257310042 90427106996592378 183597660846364734 180782816548950982) (.w4 192745455827487950 100417952547542378 54959670784885042 177966881383323042)) (.seq (.w4 232999894987115714 291962618994559858 36072497512386442 189785626282888538) (.seq (.w4 37789065987555338 76077045890353746 180782816557206834 192743574631812302) (.w4 97462465292080490 55102083294890538 141798867297437210 232999895003370434))))))) (.seq (.seq (.seq (.seq (.seq (.w4 291962618994559858 179096968833732490 236095508938465478 109286308385591138) (.w4 281272969626720918 55664715445768042 55241154336458282 54959670784885042)) (.seq (.w4 177966881383323042 274408383395597506 258606532865230125 274934624149504574) (.w4 138700443447397618 178390201994513434 10772420259024214 15981132109155186))) (.seq (.seq (.w4 274938730243624806 135039469081527990 186973032676268458 141796526525189362) (.w4 192323672787588034 196542602054931818 103099120220702306 202635807720279838)) (.seq (.w4 92966197235883305 120125328378369662 67204944637134434 54819105091422810) (.w4 218641153634797074 188101406551117138 55102083218087598 55522637908477466)))) (.seq (.seq (.seq (.w4 177966881383323042 232999895156198594 196545904795782002 139972342161408442) (.w4 88883490526568646 186831363179220002 291404986317739194 125614902150238050)) (.seq (.w4 117453807290883830 57494929927246818 104641116521564238 232999894983182198) (.w4 99577775403376378 276344730669090350 54959670784885042 177966881383323042))) (.seq (.seq (.w4 291962619070843762 295197356526210954 92965621663178359 186692515516712422) (.w4 274371403700051770 138423753140934726 93801864770821882 104641168110455566)) (.seq (.w4 55100425402255914 194852729864390178 177966881311888710 295202763949804810) (.seq (.w4 196686637980781910 15554638798719698 28078216844382090 36099253842018418) (.w4 178111600381598862 115339888760918986 97464376620291430 128285027509279726)))))) (.seq (.seq (.seq (.seq (.w4 103096075231234610 127868918134017930 232991386841060322 15839416451498783) (.w4 211358104617684202 52850262018952773 185850302292757850 55382480235072570)) (.seq (.w4 76635241168438806 183594860406179962 127867647004449734 97463856966603998) (.w4 88453986208253538 291963426564279638 140007625402160470 118290239273242221))) (.seq (.seq (.w4 52290696439731826 73543792419737270 132369498525337182 54959670767716898) (.w4 36808284323124642 275916999119668426 132087740104641842 127021430945682402)) (.seq (.w4 139970594206322350 90952077792190570 4718758268177202 193165701202908370) (.w4 183598837544588646 194852729863997986 120823290685099966 36806892826725666)))) (.seq (.seq (.seq (.w4 118861229234651146 179092484930082878 132226746696273090 291964191156671830) (.w4 21463099498930374 224546879689392726 4721498474349482 97460798764684498)) (.seq (.w4 220187410712956598 178249490219471814 115339888760787918 97183275305604466) (.w4 95214513864247818 141798965951399454 3589929107264450 352876671074450))) (.seq (.seq (.w4 218357840540140594 114917624711025766 192181075589272902 120832142718867982) (.w4 280246499156492730 52288029349055138 15555179783456190 194852729863999154)) (.seq (.w4 222297828697903038 37788026365613154 183739454800338594 191617597403369130) (.seq (.w4 234685626733497882 15595685801168778 33428488753979557 107172699075579226) (.w4 15555549091924838 14517582 0 0))))))))
def a13 : List (Nat × Nat) := [(76,18816827506695358628030),(2091,347127563336004149804053135571687798104080),(828,7741251506776946459899859179917263087045325190625680809881540647091531590025852624904),(994,1008902526885691411),(110,4372617952094335489974570177180287942780298122284648020480879701400778177191632601453883298136083)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 21745065095397817 275924562591940618 55101692476722230 183734468439644222) (.w4 132086172419691618 139967308595924654 180640073323320342 115339802825397266)) (.seq (.w4 192745455827492970 225500913410970986 225569837804357190 135181039830763357) (.w4 190776548272446090 9365947396330702 114773519898583226 67203965422734542))) (.seq (.seq (.w4 93809634200847902 128006692092839462 177966881383324194 183595560672235402) (.w4 295202746769936218 16821692591408731 84797860879078834 289716175059619070)) (.seq (.w4 68472303609776142 114490004880821446 4723040511790314 5137130941914254) (.w4 351863048306758 198511380559365162 196969019336105634 178953164784340274)))) (.seq (.seq (.seq (.w4 193165787025314762 55101009645868390 54537673021785626 54678187199890954) (.w4 55241154336464246 191621273847797154 114916430752845758 121532286669493346)) (.seq (.w4 57776237495653718 101549503461826666 115202381041436818 285916752561242882) (.w4 117449074103492638 104640094337437578 114634393020859934 17246082732594706))) (.seq (.seq (.w4 55664715553113690 191617996850005546 183736298054422462 295202746769936218) (.w4 27135459734233023 20766014426779125 492789535547374 135182616069349470)) (.seq (.w4 129270920027380098 16396413666664214 228913512712309994 17246082813599410) (.seq (.w4 178953173306508906 192886622742978666 138280189608136586 58056548344861666) (.w4 55664715385079326 191617996850005546 121530328201367486 57816932214834778)))))) (.seq (.seq (.seq (.seq (.w4 1902045701675057 4723040511790262 3588962725855314 38069501338124358) (.w4 118859713332970546 115339811449148622 192745885254623338 183599237022684522)) (.seq (.w4 67204072854327130 55383064314709534 191617996850005538 121530328201367486) (.w4 135151899767936342 66361301401669354 130677186805303026 289294637096175762))) (.seq (.seq (.w4 117448953869306438 104640657086026726 54959670750807926 55241154336464246) (.w4 121532424251576202 57781464371107466 55664715553113690 191617996850005546)) (.seq (.w4 183736298054422462 295202746769936218 68048484791918531 26955066679954686) (.w4 272264971526013050 135186902527836626 291963495235258806 192745859542357362)))) (.seq (.seq (.seq (.w4 194852729863997218 285914403172978046 141800202904077930 128006593364169666) (.w4 139969297114009434 295200466241920690 125751022523948603 130683887162296054)) (.seq (.w4 272258979957639202 199219985969651378 57781464385000674 76496432110308558) (.w4 54959670750807926 265362228710411022 194852738454194794 141798867335188022))) (.seq (.seq (.w4 114921069282137026 121532286669493346 57816932214834778 280003553201426049) (.w4 276487624265506222 55101735426133258 55383064510662170 235387355728512546)) (.seq (.w4 139968863287579974 138280185200975978 289330100559352802 130675241355910737) (.seq (.w4 41877947753109950 289289547347985850 114631210587982486 117454344108315670) (.w4 139969322896528730 89725614301190690 128006692092577310 114917590360331590))))))) (.seq (.seq (.seq (.seq (.seq (.w4 295202746656427390 299102874388204890 231871216207464182 280001491624462246) (.w4 95358476714837434 17249067738666210 57213497774509402 73397638954032502)) (.seq (.w4 55382939780712310 55522624982156846 194856655583905306 235387355675824002) (.w4 177966881311888710 117451299082276046 57249245008434146 212763400765118977))) (.seq (.seq (.w4 134475282212523461 286190415055618806 87892582321817326 129556153228398350) (.w4 78041301871169434 131103462354389154 187675255408105738 194852730078561822)) (.seq (.w4 178106798532924438 177966881371001802 96906769593339086 139972342143059554) (.w4 207378529603586219 260153459848059186 43560157582000146 220889508817602714)))) (.seq (.seq (.seq (.w4 178246363379341162 57494221187517646 178391168269485986 127440477927445526) (.w4 114777849291807370 291968928466015202 54820153173901759 66360597007633566)) (.seq (.w4 62706056716819126 93666470093589002 98308612406838814 87898225897835134) (.w4 115337878770617894 96903758764903690 139966247584466530 210617566361490530))) (.seq (.seq (.w4 295202746769935550 57212170694631530 240593607634885603 223990157544986558) (.w4 74664723026610934 54818950425282086 59322674610767518 126877197299554406)) (.seq (.w4 96901379351976930 183596324990420898 78045364881921094 192182505801975386) (.seq (.w4 202001145876783302 94508223527985346 55383231854347922 76211688605156878) (.w4 87470722178680954 78044669101939682 295200466146497638 57494221261313490)))))) (.seq (.seq (.seq (.seq (.w4 139965178159505514 87892474947602603 70601980087502 125608897910997206) (.w4 130540727147628094 251150169014344330 212447467342466846 93808405963282510)) (.seq (.w4 67205034965797646 55382016383323038 55241145709954606 194852729863341610) (.w4 191619611793886770 178953173306774482 117450865150727118 295202751065035746))) (.seq (.seq (.w4 57494221261313490 139966247792347042 98595490636404867 285487676799911578) (.w4 114918007021569562 177966881370870726 128390590288955966 52004076091809366)) (.seq (.w4 92259851154949586 114778158482656602 118580342800061782 57211543640935106) (.w4 24844265372885098 240597872489729806 115336826344380314 295202751065033994)))) (.seq (.seq (.seq (.w4 183600963559427370 64252390903450158 54959670745041650 194852712683604606) (.w4 114917590360331590 134477361176545519 214414321839702566 216814143242571534)) (.seq (.w4 80435475429005450 141094952212567162 238346094337395522 178249464414014306) (.w4 196689648837266698 285488793471093442 54540048354575970 91553058403583498))) (.seq (.seq (.w4 194852729863998366 114917590360331590 231310950678172787 291403955521519698) (.w4 291963439484834758 121953305279796566 214556876055683163 280845611751246138)) (.seq (.w4 493407996805582 141098220782551122 291400970473380286 117307365930501982) (.seq (.w4 178108911589461670 295202746710561738 285489716892732098 57214060633327202) (.w4 62983348279777410 184191865121081206 0 0))))))))
def a14 : List (Nat × Nat) := [(994,123148389580819),(1602,120900883919630229258363025),(192,2920983929730745443337189716008974),(2031,71031992609514247103447059),(406,9371873827178045243411),(1511,8113565548329476093096599626063945),(1784,1025081455991799653168779092110),(1568,76773246559046518981263379),(1308,4315539956865484466171852172599893266977259539)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 141798867287479713 141059768849601474 213854902170355130 205553610830060150) (.w4 55101735487212890 191620036829192114 141798459259948226 57494882778026946)) (.seq (.w4 139965178158981226 271836775963464819 295204524815093270 291961674177517014) (.w4 187818449640559718 75968795438945354 37648611918683809 3448190871470102))) (.seq (.seq (.w4 128282721024802898 115339811449145454 291961674362197334 271841649678060898) (.w4 271875250393385826 37648611918683809 3448190871470102 178103774910677074)) (.seq (.w4 192185950366274506 46662209419452614 128426842939785230 112948296301879390) (.w4 213857955882274374 67349332973001150 74663967112235754 76633235350029862)))) (.seq (.seq (.seq (.w4 76919228652652662 271838373635755542 75931768437016486 118580342742650062) (.w4 183600963522726594 182612622905248302 75966738154329166 244819181305404641)) (.seq (.w4 128289863625674262 295200466141513170 291961674177514794 120264455230002274) (.w4 41877741584292655 271838373669438906 120267655014058422 182894102158837870))) (.seq (.seq (.w4 179091252274861274 139966389364793542 220755660448269922 18651142572774515) (.w4 76074593279874854 57494221187519686 54959670774276202 194852712683604482)) (.seq (.w4 191623099256475186 92116193135103934 134338052756836234 68048600930782466) (.seq (.w4 287887283484954238 92118396490946630 96903629972376782 233703509377224586) (.w4 54959670745041822 295202347290269090 114917590360331590 43705422104797175)))))) (.seq (.seq (.seq (.seq (.w4 4011024861299758 236087963499954274 178107447162638178 57497128878412746) (.w4 295202347284242538 84380042166968311 83109578055290110 16262118544971650)) (.seq (.w4 493407996805742 138846420968865874 15836951093778878 87470451678711650) (.w4 178812414504668422 192180560240907230 96903647165222154 121394993669672842))) (.seq (.seq (.w4 98589348685219342 194852729863997302 191623099256475186 287917223809454014) (.w4 262693194420789045 102530071497219342 52426297236852586 57495535428373770)) (.seq (.w4 55101520784990314 179092356091414042 177966881383325894 138805477959863490) (.w4 188523571689491466 195983736483681514 299983981703925602 102531415729178534)))) (.seq (.seq (.seq (.w4 67204901884333402 55100391092325106 127865954604221962 220752370667687290) (.w4 177966881311888710 295202347280567502 57495535428373802 194818826686498394)) (.seq (.w4 138982579870441394 191615836353530562 291965350711332034 57249245008434146) (.w4 130680936316606097 114639409506227426 276487340726747906 109151068464417894))) (.seq (.seq (.w4 99574528493428486 55663349605534774 55522607864153630 194856659886343706) (.w4 191621273847795546 192182471467404482 120128455171968266 291961665587710418)) (.seq (.w4 109986674750361482 194852730078561822 114918006925499338 97041197773688766) (.seq (.w4 222267318254241378 291685314631898302 103091964804794274 55100777623259890) (.w4 141798867297437210 218609406288401346 92115007786521786 192886597043686642))))))) (.seq (.seq (.seq (.seq (.seq (.w4 57494225455486318 55102083293317246 55522637914375706 177966881383323042) (.w4 127868909603589314 117453072798652914 295202746733495898 210762808093024362)) (.seq (.w4 211129889916122 27092054558441586 136165854427552310 57494783884858310) (.w4 233698501663460730 57213373399765986 291968928466014090 109288365778962559))) (.seq (.seq (.w4 68894408843532170 98589572084731178 54959670784886646 177966881383323042) (.w4 186694949698374850 138558868412767026 76494495020026914 291682149262757662)) (.seq (.w4 99574635886743402 55663366799428662 54959683618801182 250308754952230306) (.w4 196545904758557554 120122145788595466 141796526537246298 179094318981911490)))) (.seq (.seq (.seq (.w4 221276263174971590 4718672368831290 114632434577120850 90428107792782706) (.w4 55101512148392110 177966881386333722 275916999119667346 132087740104641842)) (.seq (.w4 127021430945682402 57216951053389486 7357222344663146 62561621263713202) (.w4 189365067486006454 33851053386831094 275916999119667426 118855714546453034))) (.seq (.seq (.w4 218355894751791626 183735589270263982 132226901318112354 118573079961868814) (.w4 295202746769936266 178810485962511686 177966881373230090 10493061719367786)) (.seq (.w4 47641188389160342 27233539367960582 180782747831965970 263293665047937742) (.seq (.w4 125469191093164513 138001141091081718 55100687514673258 54396703605196314) (.w4 141798867234919842 136026998112850882 633397328581718 225819886424358970)))))) (.seq (.seq (.seq (.seq (.w4 295760568472897090 178247570215869834 295201032934722750 181627280138374998) (.w4 180923549742079270 292073593528456142 221598723913352754 99995662712507294)) (.seq (.w4 127725217115342350 177966881383322710 265614374450695362 71010977303567002) (.w4 69600664504698418 247351923321931830 130395686048040578 104640605538423906))) (.seq (.seq (.w4 105625613218154014 194852712683604942 141798867286560302 92819876223194050) (.w4 134869247789044942 23996426928719598 295761736722319291 266066345842253834)) (.seq (.w4 181908750818548598 118860198651830146 192467425403671502 235388970701232814) (.seq (.w4 194852738454194794 177966881383321134 34278587147291842 136026375492144982) (.w4 28184850098495154 180923519712691622 239646266758730690 62559937710726457))))) (.seq (.seq (.seq (.w4 14292167418649994 198797773444550266 276480962874119394 192465698829836394) (.w4 99573450247441310 127725217116390958 114917590360331590 117735316439631010)) (.seq (.w4 138142853641339598 76610653230166 179518678684996666 30900071604749494) (.w4 25270498906538414 178390197645020954 41734538773337098 183174056636784838))) (.seq (.seq (.w4 61545587602431638 155022942686217778 69458672948285774 264522081659329866) (.w4 148412330910617862 149678925357191378 151086257292382386 152493593522278534)) (.seq (.w4 73117809000124578 146859889216000094 146582210972948246 245802488112286130) (.seq (.w4 115339832924639278 183741799849992298 240314705375205922 55100966626205334) (.w4 106329300666615322 145771295303599630 0 0))))))))
def a15 : List (Nat × Nat) := [(1931,2698718240108339271491026375300109601940521102),(1778,631417429750772643746934276115),(2072,5172613679919905175748012988833811),(1808,347128228234000347693605885809639459766291),(2097,3087269907),(1870,190082904378677810295192229337522252223608837273550867),(1757,90469361850696059722592616378619403467061088370901286938502524999818715332627),(494,495224076234296749230697848851),(504,23203959110615646879566738071307740754718178410515),(1702,149741191130588330615355136533595169120270),(1890,2832475066949094003085941260270409373565739022),(1035,567700390651846364740470818806899823523792442048949484839437229058246102519261343965371826213683954343136969552453636)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 147002001003581485 239328512162205734 194852721273801222 178671831474048558) (.w4 143345519333150726 142219576475324382 141938084351774662 191618439215912242)) (.seq (.w4 155730757620274122 86204427255778530 115342031886032206 223388296106020102) (.w4 223464264363082662 244672752719168117 25544174155530906 223424592004452090))) (.seq (.seq (.w4 155728021665419090 54820844621206490 57633962217637394 54959670736526846) (.w4 283806055453101286 194852738454194794 191621273899175470 155764722243801022)) (.seq (.w4 74810537254786621 267723675877182366 17390144450528166 47218962841534470) (.w4 117166619848806138 200380589074484498 72728315536807877 89300189137804541)))) (.seq (.seq (.seq (.w4 263954600451973342 200347315901894394 56507890605166418 157701146883198586) (.w4 160516948921225638 163893785355293154 166567883536536138 170086423827124882)) (.seq (.w4 172619780225045242 175716086575862598 181908746513093486 173044754351332186) (.w4 187395593070512942 166144124897530830 176701296244757602 192463435375646242))) (.seq (.seq (.w4 54824435215703394 97744923774092818 114773081809421882 275497848997872802) (.w4 78886194863344914 276628443325734282 55100498616716474 183173738958751258)) (.seq (.w4 141802028320099522 20585841778955202 10486383857179386 55806530979168982) (.seq (.w4 63550090714745186 137999925709833970 118999192193535610 242709192661344038) (.w4 203019567361496598 119277853985540826 183738393999381466 180921634277498210)))))) (.seq (.seq (.seq (.seq (.w4 60168469639928354 55664715384555022 266068437353039402 58062458408207974) (.w4 127725217115866654 141802028320099522 183178283031139266 45253576186760378)) (.seq (.w4 182331586116912542 38633361857650130 212031845237782 28500206827929610) (.w4 279861974069871394 97746384022085070 180501272852501526 295198155462347962))) (.seq (.seq (.w4 183178282981327822 164841767274356374 162204978473800290 161923451929563694) (.w4 159672519696519646 164738038488437150 166004615755534698 167271205907140910)) (.seq (.w4 169382216694305030 170930286118375634 172056147371823278 173604216795107474) (.w4 148552918099628138 8941488539374438 133918066120790914 181624393950237550)))) (.seq (.seq (.seq (.w4 262550927908735458 173042525226473418 99716137825146382 265930315618913162) (.w4 251008143086131882 276482947088321342 52285581142855506 34272561381311934)) (.seq (.w4 178953173366148950 143767740388414482 142360322553876458 141939192419782602) (.w4 166146044712260914 176701296244757602 180925224778274338 178389269913738934))) (.seq (.seq (.w4 54820844711122270 103374878588732946 55522637881215202 58062458189975634) (.w4 127725217115866654 295200427427828822 291965767356846014 235386823229474767)) (.seq (.w4 120124877429478726 134897202762391247 178953173308869062 295201032924504170) (.seq (.w4 134897202575083747 109004841995803430 277468169530444002 181488539747287446) (.w4 283802696683033642 118860198502407462 192467524187919310 117735316654201518))))))) (.seq (.seq (.seq (.seq (.seq (.w4 54959670784889878 291965522627726678 194852738454194794 141798867335188014) (.w4 183173992287376322 110556127405247806 110588121630575422 134897636365113265)) (.seq (.w4 137993843993811614 221595154715970630 188101316286420502 178809811716740746) (.w4 183741800013698014 117735316631525922 109989540508796438 55664715385079326))) (.seq (.seq (.w4 191617988260070954 136026289501966270 35825912657974358 62421283122913538) (.w4 260582960953100218 115340876560796102 109988015795544170 127725217115866654)) (.seq (.w4 114917590360331590 136031791203421526 133215272015797067 117023902328098014) (.w4 13305793775341306 117166654229775102 74810983862968426 127725217115866654)))) (.seq (.seq (.seq (.w4 114917590360331590 42854567364595482 130394603664114450 96616511358533887) (.w4 167834606835274450 166286567474926314 165019964438418194 35823005961491262)) (.seq (.w4 162771978563293738 110413509692954178 8940157064647946 191056026117280242) (.w4 156293780591808942 152915973493690686 150101133529387234 147849256403931290))) (.seq (.seq (.w4 146160355002224734 144189965739167786 142782547904368634 245802002954913350) (.w4 176560550161748834 177686497314935722 106614074283333162 178529715421645618)) (.seq (.w4 142219576475325402 190914734594396102 176841724493369298 109993680943780326) (.seq (.w4 54538828363138590 120123932511503882 93810446069472710 15136463382447654) (.w4 242143992099835674 187399269471687698 194852721273801222 114916486600134190)))))) (.seq (.seq (.seq (.seq (.w4 193730691250590678 71822619385294 211344605381826 43276792727405766) (.w4 177966181369716054 178390287850083338 295200474822018202 193765927223496518)) (.seq (.w4 134897636376511229 125469191252543214 119987313900061606 17382572338779522) (.w4 70375187088714 264235942244713678 118860821346849834 180501272852501526))) (.seq (.seq (.w4 15132945932034154 247350334153625370 295200474822022230 37507861570164099) (.w4 27654918609764746 137852960678281990 88034668492820218 279578364359018958)) (.seq (.w4 291965363632671706 194852729863998518 177966881383321134 295197343646158018) (.w4 10485575592677146 239749968703593210 24137701245651994 117735819085550554)))) (.seq (.seq (.seq (.w4 194852729863998518 177966881383321134 295197343646158018 40080589837635354) (.w4 180924430237900069 209387706762335170 119842088281904109 109008501253538598)) (.seq (.w4 209348326049382406 137994329372034630 203019567361630446 15130544894842242) (.w4 180499980131962694 240315134905622726 55102083317702294 55522637908477466))) (.seq (.seq (.w4 291965522627726678 194852738454194794 191621273899175470 193763844099739582) (.w4 109147993250927841 238735017451916386 10491244895636438 201889856752157086)) (.seq (.w4 101122507529590370 134903185574529206 125469191280197690 138001712409543590) (.seq (.w4 47639710720793218 42855877316771846 181908750818680150 118860198590749990) (.w4 178390206234957006 264272101713581066 0 0))))))))
def a16 : List (Nat × Nat) := [(632,27320693173751158883643575663799390474289976104920324544544913),(1587,2576175533992838843947901362872339),(1347,745940990014706419046421077611642151338028),(516,8681468068493806431469153889124396),(499,628941247403853473794398355475),(1971,42374274424413263212097062427126153235),(568,42373199322991629799057038632233992211),(785,11034262250279994639721009849671814),(1757,2843673079246145496072252561097077492772241427),(63,2262154250242733475797089727408141726462102241017386393614),(284,190836675164026291844729417969728130792196135136264211),(1487,500916415587240220380443307229392834789395),(1376,2843625439548359314656709119406733554318729230),(2107,694256119678084095226035463009355347509410),(1696,154147450979882724417347774),(1467,21269940117223319196876864482491793420),(1877,1881182517698337308432814762870490141440857732427660753104679691505668135561349489006574875779682097715352715062421970790392817422648102253130058283253296660484)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 60167237008039253 90284758835595198 120122948908025366 30900887426501894) (.w4 268177957954457414 55383064535438434 55522637908477474 194852729863998518)) (.seq (.w4 235387347064134318 183738222166086982 264273411755938902 14572624329120821) (.w4 264801563752468050 233134357517502130 32866032546809614 137995136832839934))) (.seq (.seq (.w4 119843677371960410 274652539532939002 203019567361629818 137572159763979606) (.w4 180923953384857838 295200427428221902 240315134992127078 67204111451889302)) (.seq (.w4 60166953507949622 55664715384555022 183600237731579434 55241154336465002) (.w4 235389039293175202 114917590360331590 188098769444050307 92819747450459290)))) (.seq (.seq (.seq (.w4 53692973415206738 275500967331435622 99573441657244946 127725217116390958) (.w4 177966881383322710 189365440112987330 109145261741903162 264238785554620654)) (.seq (.w4 120127630551879002 93809780232226766 58057368702487310 55241145711003174) (.w4 194858386335794730 291963426552880790 183738394107645158 191621273835343122))) (.seq (.seq (.w4 183178283018424254 90992569603491791 183171617117767218 92820013664769126) (.w4 195380595345790158 58196830540859050 178529762469547210 117732511962436618)) (.seq (.w4 60166953507949090 239325759003887334 183175560026854922 194852721273801222) (.seq (.w4 141796526537248310 60203971889927106 248056714580659841 32863923791273730) (.w4 118291695272663078 33847578755407854 633982304322318 275916999154794506)))))) (.seq (.seq (.seq (.seq (.w4 276624994579844402 64252554161493362 55100498616714854 192180946803426842) (.w4 295200427427825614 291965767356846014 215935016116100886 178390287705773818)) (.seq (.w4 220156187292537830 33567005727072026 14292424947991302 188063070766170830) (.w4 279295948769925874 235389056465177166 55522637908478878 54959670736526846))) (.seq (.seq (.w4 116182303597335970 191619521513988294 276628078279200386 192180633196106838) (.w4 20204171739367374 50461628759346778 252983222486372050 50742176115524066)) (.seq (.w4 3307754065560830 271975198600659706 228769249069040834 130676482627411634) (.w4 180926586141739382 117735819026305998 179234781578071226 114773704708396378)))) (.seq (.seq (.seq (.w4 54959670736526846 116182303597335970 191619521513988294 279330875528384386) (.w4 250726612377870113 60166279263880770 6973225417772322 351863082517442)) (.seq (.w4 100706093236814906 183178282962324786 54541667464975730 57634786823177738) (.w4 58062458222747754 128006692092577310 116182303543596374 191619521513988294))) (.seq (.seq (.w4 94788139469151191 87188886289059586 108018928077313042 128006692092577310) (.w4 114917590360331590 273771612619083650 180782743395702506 29244082445555030)) (.seq (.w4 63826308652795745 272539247976318706 6403789829906414 139543231923683330) (.seq (.w4 280565828976316034 242709192680741018 203019567361496598 119277853985545174) (.w4 235387042185546958 192745885315833526 104640283300140394 55522637908477814))))))) (.seq (.seq (.seq (.seq (.seq (.w4 55100498616714854 114916065696351770 177966881479789798 192181303376155974) (.w4 61545119601461198 115056841709914426 6972679956922790 38069501338125514)) (.seq (.w4 239332519416497202 295202600684951006 193027351711520114 90284758835594982) (.w4 128006692092315158 177966881383322966 10632600698326210 215970096395126158))) (.seq (.seq (.w4 36100473580749866 180918486059784130 192182557400830922 192886609927803878) (.w4 255059702975759510 224976144472541426 73964072119769858 95774487293003826)) (.seq (.w4 295200427592716158 89722431772759138 54959670750809110 194852712683604922) (.w4 177966881424086666 130678664389135554 62560435710625843 220187410482531830)))) (.seq (.seq (.seq (.w4 73825709667583002 268320009479194806 276480056508356234 114634277265677270) (.w4 64252253591771682 55100498616714854 114916065696351770 177966881479789798)) (.seq (.w4 192181303376155974 60174052223977422 36803886151042058 37789177412386834) (.w4 78891477674565282 276487340805786190 52285581126733694 139690480667264446))) (.seq (.seq (.w4 192745885315833526 103374878684943722 55100498616714854 192180946803426842) (.w4 295200427427825614 291965767356846014 352966888425063 275924562591941586)) (.seq (.w4 291963439487194126 279334616445424982 117166645756628737 265967578695799770) (.seq (.w4 239750436752398257 14285591664860550 110556059659079298 188101316286420502) (.w4 178815502428739210 117732516363965406 55102083305512630 55522637908477466)))))) (.seq (.seq (.seq (.seq (.w4 54678187199897350 291965522627726678 194852738454194794 191621273907564086) (.w4 92819880576880574 285028923805998870 196827040554486614 120261805279743046)) (.seq (.w4 117732516349804846 54822841871964706 55522637908477458 191619955292837282) (.w4 120122953317814206 87618137080957518 55102083379167534 55522637908477466))) (.seq (.seq (.w4 54678187199897350 291965522627728470 194852738454194794 191621273907564086) (.w4 10664371749457854 43559302766068721 279301858746631170 180782816432947630)) (.seq (.w4 192186049315015886 42825813799015782 39203188231308710 135182014859903286) (.w4 198940817379761930 118854061088117986 295202398876802818 109992237876843622)))) (.seq (.seq (.seq (.w4 55664715385079326 54820007196165674 210762933731132946 55383064434515398) (.w4 192180946803426850 177966881383324194 117735350879325378 103204142015910998)) (.seq (.w4 109429468243498246 87617463946906654 10634118030368534 279436042030489030) (.w4 109989102458576382 54818941838101370 54959657848997406 70304240330544546))) (.seq (.seq (.w4 116187706654006966 117732511964668102 177966881383324194 46093050030360527) (.w4 31737736223595410 492604859817398 181768004571299846 27233539393651482)) (.seq (.w4 14293017675897498 198797773444550266 245944819062347230 112664570772266470) (.seq (.w4 118574974174830882 55101920091116894 54678187199890970 55241154336464246) (.w4 235389039293175202 114917590360331590 104961122 0))))))))
def a17 : List (Nat × Nat) := [(413,6021827365200126784298178024109536124341395560),(1762,10425472995112120904929457618444302),(605,261358128019319501597505757106626667634702),(207,1272640748392172019206993584147),(468,2620617986732305868285383167857872961345421331),(1906,21925134052066042841202077518828253649867402010638),(1984,37222886893860390243662559747435134995),(75,5172611203737558391694295677796371),(1497,37222886888904700745471320534269820947),(1950,5172569108336019260216206908719123),(499,8265069199254656122899),(800,54509910520298678129750936078046748176178700318585150208702836339913636577294)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291962017791544449 25265972156499106 269305394214576326 98590229194283926) (.w4 127725217115866654 177966881383322710 9077973050428610 20196420145578378)) (.seq (.w4 216244458906124290 178390201940775974 50286631388122342 182190247140595066) (.w4 353392249210058 262546645694349314 137571356825424878 180501272855252098))) (.seq (.seq (.w4 117735316446582110 196968194754413262 54678187199895050 54538661032299718) (.w4 98026540543444490 98590229367163542 138142063291860510 93809634213694026)) (.seq (.w4 127725217116128806 177966881383324194 183175443986325610 283800055200157018) (.w4 55101735426137574 55383064510662170 235387347138577954 114917590360331590)))) (.seq (.seq (.seq (.w4 92684546055672930 269128143127383894 6090335737023630 6548057752928434) (.w4 128989397738784306 14566783218425826 295202330157714666 183173670164696338)) (.seq (.w4 269583404388876475 6550892465815558 96340460937088494 248193556559498530) (.w4 242144859766595458 180501272861281586 180926118146018602 41731493640210950))) (.seq (.seq (.w4 137996700329124038 68753701311029286 55241154336464246 98592213649660450) (.w4 54678187166991902 114918006959052194 6585067646291902 128987611109595677)) (.seq (.w4 71706194859986554 127725217115342350 114917590360331590 87329451994159647) (.seq (.w4 46655884008558302 43284334664682742 82266609062975490 127725217116390958) (.w4 114917590360331590 247667002160910150 133914234929613077 295205791844074202)))))) (.seq (.seq (.seq (.seq (.w4 194852747044391202 177966881383321134 246220640721800386 46655673585173694) (.w4 44967175905412170 351850171924874 28500206871707650 247633089236501282)) (.seq (.w4 240594183164729886 199219981499571022 6550488874027670 180501272852632598) (.w4 118576941127373838 54538661032039774 55522637908477450 295201097374566986))) (.seq (.seq (.w4 289571593616170646 94368637133066054 55383064510662562 183600963688400418) (.w4 54818928950446834 191617988260070930 183175272212663490 137996545581843898)) (.seq (.w4 138136724723015718 55101735366624790 55383064510662170 183173738958751266) (.w4 177966881383324194 291962017855638722 183173240811719291 209066189890289851)))) (.seq (.seq (.seq (.w4 297030298181632222 96339021994721286 248473343548919074 262554445529811686) (.w4 178390287781534434 192462134004225034 265362211530017522 194852738454194794)) (.seq (.w4 141798867335188014 183595560672236482 275499223483614362 134869089056394514) (.w4 267471869372734110 55102083479967746 191617988260070938 15132787004739518))) (.seq (.seq (.w4 137856521204862790 78181377790483891 353160349814354 179518678685254746) (.w4 130397489934310834 240591958365113542 95355728072215266 286899565677841746)) (.seq (.w4 183738299509578466 264664180688096554 54396703637181462 114773116170210062) (.seq (.w4 275494898435295818 6548491553148178 93809634213694074 291967102977377830) (.w4 54959670774273122 127725217115604502 177966881311888710 264697621250908358))))))) (.seq (.seq (.seq (.seq (.seq (.w4 183178051155598697 55102083299872042 54678187199890970 55241154336464246) (.w4 141798867335189922 68755865953440706 111683272872791382 270148488924171610)) (.seq (.w4 240310938602767986 191617988335179170 291965350711332034 117732499184094438) (.w4 269414071880060090 96335053561987762 37791011363425570 118858819979777546))) (.seq (.seq (.w4 98590229273449678 54820006987105822 55383064510662162 192180946803426850) (.w4 177966881383324194 98205185391796330 248056714501358341 221595163305902766)) (.seq (.w4 98170138536777238 183741005277368190 104641331267700246 55664715385079326) (.w4 55383064510662186 192180946803426850 177966881383324194 291962017855638722)))) (.seq (.seq (.seq (.w4 183178385955424842 248614307570098374 34974410512335834 228769249070481410) (.w4 180918477477446806 115339888760918990 192323247588838630 55383064510666086)) (.seq (.w4 235387355728512546 291965350711334214 279998004200541378 192181303379170390) (.w4 52432928794771863 183178385945202010 55101735366624790 55383064510662170))) (.seq (.seq (.w4 235387355728512546 114917590360331590 139690867166352482 55809145433724246) (.w4 14851793019012678 59465134433960350 194852729863997042 141798867294948918)) (.seq (.w4 81805369241834434 220610108305245906 56508496255061250 275919833841606738) (.seq (.w4 42854567386612542 265224051022698434 199222691564952398 6826848417286806) (.w4 65935528515933410 276480370251072662 14293692068204414 115339888760917890)))))) (.seq (.seq (.seq (.seq (.w4 117732516363963622 59467475262704938 54959670736521970 55522637892356878) (.w4 54678187199897350 55383064510665814 192180946803426850 177966881383324194)) (.seq (.w4 291962017855638722 247209522551818826 295205791844075974 275635124966562675) (.w4 37514961160309786 109992216389419402 128006692092577310 177966881383322966))) (.seq (.seq (.w4 295197343646158018 134193785729751923 186832342484585730 118995270918542522) (.w4 42862195451694722 198939782267076610 271981391912176278 139545473883507430)) (.seq (.w4 111678575105220374 6552503296003418 68753091310849366 93809780438801782) (.w4 109989231312964102 98588382351918966 54537475448309286 55522607802418718)))) (.seq (.seq (.seq (.w4 128006692092577290 240315126324073838 114918007059318734 291963439484571582) (.w4 183597643734387942 70337058166084710 62564326912888301 222719968090722042)) (.seq (.w4 265504349215591202 297591023321157458 198093531912279002 183598837644989958) (.w4 117735651525857098 55101791238950166 191617988260070938 14992049516384190))) (.seq (.seq (.w4 70300125745581850 240353454603313258 13863516871398753 280392210254861254) (.w4 134900415455627466 24981658057507074 9647074406105474 351863061284010)) (.seq (.w4 181064656458679094 260434724375303150 119278094523632862 180642074765759430) (.seq (.w4 54539403947216102 55101146998703626 191617988260070938 14992049516384190) (.w4 28821590753611546 90988777032982797 28960232295172742 0))))))))
def a18 : List (Nat × Nat) := [(1913,306291020687243167940965542451550200528915),(800,90397239866739141363451213135310225542),(1671,315815271117441612835412033933559218954259),(331,40877817830201924656823333070135623699),(670,5152289174612446237091460381040654),(46,90397239901406298277472841936040886406),(697,319902813662314897233582351757141428404243),(396,34564106574387827809277217244753289235),(499,927854232776998931),(1707,507613449822688230473780690963),(1850,1272625937095400753102837669902),(204,1532675900218379869138233115863072554237128662509357785102),(205,68140478186169746955649924520390001216607988834014256968614676443490591238295325950705677)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 262405186651882501 137571859137501830 138134895217673010 180922192380631726) (.w4 180782816549082054 197950775897558222 121251395864303102 183598837732279902)) (.seq (.w4 286474784913166154 95211056318319890 194852729863997986 177966881383321134) (.w4 240350035766742210 114491675702660589 28821590807221202 118293975732787257))) (.seq (.seq (.w4 179511544962287634 180496062917707114 117871239504532990 14429571928623182) (.w4 295205791788371318 119278571432906578 194852729863998366 177966881383321134)) (.seq (.w4 70304429374246082 23581751143928918 118292786108501486 7952546657142802) (.w4 181064257026457610 218213477869098338 14434154695167826 180642074765495530)))) (.seq (.seq (.seq (.w4 198375535187665094 121248943362875342 70305159606240862 91270544101807202) (.w4 194852729863998366 141798867286560302 218252300158833602 262271269613276165)) (.seq (.w4 95780848231844986 183598837572115834 100419520209424202 194852729863997986) (.w4 114917590360331590 117871239504530222 134870686679895598 195279555259859242))) (.seq (.seq (.w4 262267803532856954 198234797789877266 117876389175428702 137717235206002862) (.w4 55101512066074198 183173738958751258 7673700088223046 180496690123833702)) (.seq (.w4 130358484228181266 23580347685734418 95918248564035054 179516209064250658) (.seq (.w4 286476665869108586 183598837570145554 54959670752120650 141798867234919842) (.w4 137997301474988994 198096924823199922 218219065660347898 107597925672524462)))))) (.seq (.seq (.seq (.seq (.w4 194569983619039958 260440600076291294 185140168091829038 116184309393725498) (.w4 198375535110070470 118857011712563374 194852729863998246 114917590360331590)) (.seq (.w4 117735651508951726 183173738842754326 197956264719353278 291962064982709758) (.w4 294535712582864706 117729986442496537 42861615560169531 185180858764821282))) (.seq (.seq (.w4 179511978555409189 28645956711684686 52284941316587522 294497392728278166) (.w4 180642074765497282 121248943362875590 137439067354105438 60307892009014358)) (.seq (.w4 123360014232127782 4440324055305394 15270981929213218 105767892652461894) (.w4 238483009171558222 34419406282759806 137437491309907798 180642010340987926)))) (.seq (.seq (.seq (.w4 114639693066736658 198234806288061906 291961669905223498 117735651525861302) (.w4 55102083273526550 54396703607031322 194852747044391874 141798867286560302)) (.seq (.w4 266880797131215810 177966881452133494 191620874385429590 138106807034909794) (.w4 100275866604995278 192606200031810970 70791825136874 14996688043835750))) (.seq (.seq (.w4 178111256624303898 114639693067523086 198234806289372666 118861718879145334) (.w4 98590207737667534 194852729863998246 240312171372810174 70304223150413998)) (.seq (.w4 183174043826984034 125468160409771427 100279577237589214 265504349335525566) (.seq (.w4 198375535169967066 117871239504530738 54959670775974546 95355079478941090) (.w4 191617988285635246 15274220219077730 291962064982707574 136024382645666510))))))) (.seq (.seq (.seq (.seq (.seq (.w4 12636779728408390 137961207636760761 107597926585540826 55101632460294806) (.w4 177966881386333722 114917762205423790 117871239504531274 291962065113779758)) (.seq (.w4 100240661724991258 213432380485995322 125471682106827070 222859803586273622) (.w4 178807363483672850 198375492236678110 109989411719550466 93803230405266190))) (.seq (.seq (.w4 137571360922732070 24701179518459298 240312171307273978 194852729863998098) (.w4 191620874462367678 286475360279794786 198091912652721426 136031791461238734)) (.seq (.w4 64678038150026326 52994190697238354 136023167007000018 197953279771615338) (.w4 109989355958900230 55664715385079326 55241154336458282 118576765057570210)))) (.seq (.seq (.seq (.w4 127726054807112342 114917762092438854 183177986628063050 42861164588597607) (.w4 47224627855950626 138138056074658518 211883958872509566 107597926585534374)) (.seq (.w4 95357793894334898 54959670771129006 286474857843071150 114918006959050570) (.w4 177966881372967878 117732511964668102 57356571855621398 21009274108184526))) (.seq (.seq (.w4 121105388378456706 280282399642291422 5140201915749962 354749359784554) (.w4 54960911963194910 265507218371583650 191619817909587250 180782765009865922)) (.seq (.w4 183601062419173310 57356576150719762 200801414408374222 286510020572810793) (.seq (.w4 218357934786418605 178106798532927438 240349876857017290 17811635269730561) (.w4 182466971856340378 206814583356200698 13863787253663138 5277657961267462)))))) (.seq (.seq (.seq (.seq (.w4 127586382270365834 178108812864327010 179238200222618574 50883775879812442) (.w4 257198531017375882 54961710990558750 240314838563231806 178106798532925002)) (.seq (.w4 116184227755529162 57354024926781638 235141361567074254 275915994144375849) (.w4 218354670708006030 141093255642550066 13343885822596422 4718401883278725))) (.seq (.seq (.w4 43136197150444726 37789697103432226 222300809496430106 191619817909587250) (.w4 295202312943504578 198094055838389346 193171112742815326 140492738698483046)) (.seq (.w4 182754292384727810 191621265185643182 114636291620146370 137720542330816094) (.seq (.w4 104078415728777755 100701313164184458 118293142577782563 121671254536034342) (.w4 5145476155645070 95212104200815638 55100390991269034 275917523156010034))))) (.seq (.seq (.seq (.w4 187817805517100450 178810485974701270 183597484677731294 192746044243514874) (.w4 137718807110948202 114632829873489502 117029480669746278 217513325384634126)) (.seq (.w4 493240679334674 84090797473595394 213289345086325454 194857716320898442) (.w4 191619611800048714 178953173365624002 177966881371001802 179235086538055786))) (.seq (.seq (.w4 219061616971847014 353160249675122 118861366895379506 295204056580558606) (.w4 70300125739422822 218326204756074602 128708717590940978 114918007059058606)) (.seq (.w4 70304425004569702 5137052761689930 121671722654302634 295205302368797746) (.seq (.w4 273492435499423090 775123520127954 4433379064741890 115339888760917346) (.w4 34411416743026794 280454653574972454 0 0))))))))
def a19 : List (Nat × Nat) := [(204,703211906145559771663179186195),(1550,1138981309371596595527346110604),(1315,1277592810338199712432422191123),(764,1173638189751996654631991599263),(978,923316543524438035),(1426,5132046387854764102750592942997523),(2035,7084283890211855130643),(1707,579424854795092819328083812371),(1298,345758789569961647676586790594715179966478),(94,41875306769179692594036298097214251022),(358,42041703726896623878062433997915684883),(963,23203947990188228210257079097965095350778246357006),(1670,628941247366901438855581532179),(1003,2497985664881648467979197844847702275361234958),(1943,167636979935131317754730262882077333841736636932669448),(1992,400381481735765836858059984316736954777918719389859870)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 4855612999540513 274092922327335038 141233696888266334 114918007059058006) (.w4 295200401719366670 117871144858096742 291962064982709762 137717518787876210)) (.seq (.w4 119278094617844251 195244230211343446 114492839506151170 218216398513572870) (.w4 180780965345959290 57072373795984598 55101512070924946 191619822211106330))) (.seq (.seq (.w4 73714766532644798 63157526348238629 187679172424308841 73717257618918594) (.w4 280462307223080489 274092922262722477 63121169470398242 178249464390161734)) (.seq (.w4 117732516254781374 198094055841402042 70300125817280006 235105644475392106) (.w4 140387266112163447 136445736093259463 118292786016751098 107174932485442182)))) (.seq (.seq (.seq (.w4 109987470291048134 34411997382904466 285627138542732338 73682021741043362) (.w4 191619817909587250 141798536571718850 183738393940136898 196543499630087442)) (.seq (.w4 198234806289372666 192748900277749342 235105644475389290 23721951749181046) (.w4 90993634653703710 178812427206331406 65235159905963282 109711080647625350))) (.seq (.seq (.w4 126877626794445450 118290866239774674 33707768806966282 211129887424734) (.w4 4996350582128642 4437150160322698 120545552214066678 114918007074393674)) (.seq (.w4 141798536571720714 117732511901488066 197953275403373754 193168252413875710) (.seq (.w4 120264386604766566 205132223055862298 183734936655955550 110234273174855878) (.w4 185709534933747246 191620036981360170 183738222166084802 53552235681716803)))))) (.seq (.seq (.seq (.seq (.w4 205132107204726314 183739965902753398 291962064982707386 40469828855500618) (.w4 195273409082494342 112381777218832114 100846512951597114 295202398822533166)) (.seq (.w4 198094055838387474 291961669976921606 193027347403969906 70304373530105962) (.w4 91271166796960866 187820124643591710 114917590360331590 353087118705866))) (.seq (.seq (.w4 137715259712537650 140811467263739479 4715171897347254 295200607840043134) (.w4 57356571778026770 192745885417146318 54959670767457642 141798867290887586)) (.seq (.w4 5138041565942722 118861229234651146 195315624261128010 47221110299492945) (.w4 120404612865131222 118290861937728798 178953173233243346 198091513220636870)))) (.seq (.seq (.seq (.w4 192886610020599390 70304373530105962 55101512066077794 191619822211106330) (.w4 21747448957439934 275916999119668246 262305453317623090 72699135472373509)) (.seq (.w4 114493939208752418 121667702818938654 198232250708991262 193171112742815326) (.w4 55101009685189990 191619822211106330 2466413052759998 37788026365608162))) (.seq (.seq (.w4 195277467829214882 120964651036744991 187536313266932722 192748999268434942) (.w4 54959670771127658 141798867290887586 43137163421881282 118861229234651146)) (.seq (.w4 139823160689069703 295204885618691458 291961669976788154 187820889276093810) (.seq (.w4 70304373462340822 37788026365613154 195277467829214882 139826098544350639) (.w4 4433696968739814 195281788568932246 55098737530962066 219910745889768498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187679172466382242 177966881311888710 114634277176549574 57356576150984146) (.w4 192745885417146318 131067746590723914 242846257819490014 183736298067138622)) (.seq (.w4 127299044868135671 25544638086716214 4855445726760194 116321933104451094) (.w4 84093945778342178 104358529147019046 185845517760268910 141796526537250454))) (.seq (.seq (.w4 114636287325180866 137717686296450514 120547394816249174 187999010045757022) (.w4 105208863984126041 116319974621122070 60313509622025534 127441367089612534)) (.seq (.w4 252561727282021082 295205791842376586 108721987414363338 86069536215731098) (.w4 68336355033942202 6826865760732074 492819611321382 5277657961005078)))) (.seq (.seq (.seq (.w4 257197908150386846 128566786016610394 182612472685333858 180782812199066358) (.w4 114634277176156358 57356576150984186 192886610020599758 182648034999209802)) (.seq (.w4 121953322198958849 15270843364384966 182895029871775294 182932559290766662) (.w4 134478748212599841 215260713794603394 147849230632292422 150101094872322166))) (.seq (.seq (.w4 153197396927910078 156575199730667798 191196746423669114 162345621442597322) (.w4 165723432835420710 169382702024692342 171916071307645666 174730911271818030)) (.seq (.w4 176982784102568822 199641549793596334 94228234712847006 68329487426852814) (.seq (.w4 275922161762896186 46376178786836270 78604986071581746 94507733961080842) (.w4 205975037335505822 54537475554218226 190494008135714334 54396733786887458)))))) (.seq (.seq (.seq (.seq (.w4 194859417280120346 114917611871604834 180782747830129626 143345519333150726) (.w4 142219576475324382 141938084351774662 191618439215912242 117732499184096202)) (.seq (.w4 117873154964132466 180642564381152774 173042211734099306 192745022039987546) (.w4 119282196233262586 137717591793144902 114632829873489502 87190762232583270))) (.seq (.seq (.w4 269445492743543738 220184919371088094 249600472018650022 14710939564182342) (.w4 295202321509712282 120545238759838806 291962004865222238 249598938715294011)) (.seq (.w4 29204169265710078 4855612999532566 6691956409048206 251571939249291274) (.seq (.w4 295202321571452194 192886609858335830 137717591793146394 114632829873489502) (.w4 75228110074909798 295204292903640670 198234806289239318 235107860729763186))))) (.seq (.seq (.seq (.w4 57354729312162894 183736289364222058 111540877453792326 191620754257810590) (.w4 226909684055084226 187535239411990718 185710793251167838 195278846573090082)) (.seq (.w4 198232349490353254 193171112742815326 235106177102714214 121669137197340079) (.w4 139824273212609607 4436780687890014 196543401014006854 120262432394515826))) (.seq (.seq (.w4 198237662311552430 70304416489477638 90144038527634334 54820006986581518) (.w4 191619822211106322 5140425331511230 118861229234651146 87612420646866762)) (.seq (.w4 55102083339985042 191619822211106330 273561999997210558 291963649853825197) (.seq (.w4 139823697589739695 116320000389224030 294352592191037010 5142727300292190) (.w4 90145116515402774 54537449627782046 90179214293665310 0))))))))
def a20 : List (Nat × Nat) := [(1431,82421345071800017637236721667393585286),(448,8265006107077358100499),(523,2854839790716543542407951458643797141587828755),(1992,8265006125769190006803),(1680,633896029912437530064476684307),(1670,8265064688508203171859),(405,626468691834339122135641096211),(929,1471371587571722094282377109923505895995221982624170008590),(1725,2687563784120366665082769117890501168201064467),(1335,42041723967216266231013496984900468755),(534,344405803145091276305616041578321758281745),(1933,211461598551937708770697115752919184789648430611141643903749464078),(1299,39881586521957955816530671993979297806),(1319,4888640132987913329551019179229203),(1387,8265064661569161658387),(1297,76170591425655933249937424),(1943,348491019236703596027517289359529567289363),(2091,323986035891552076639442791595320562311184),(640,758416384484381361644706616329204775705706957173707230793298052230262904174032605530006197976748520658024697115821663129876041941000)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285628409885820425 73682021741043362 191619817909587250 141798536571718850) (.w4 183601062360847298 196543499630087442 198234806289372666 193171112742815326)) (.seq (.w4 235106177102714214 140493949932866906 274092922439927246 117732516196062534) (.w4 108721987338210582 78610449495427994 33005026479377942 37366011498142002))) (.seq (.seq (.w4 774071225615294 5559291851374598 75232036583178382 52285040047887582) (.w4 190355130366889542 183178849956729866 198375530815098130 291962064982709762)) (.seq (.w4 235106177102714214 274056884300879278 51726834959486522 117870397543486894) (.w4 104186735881684942 99997170437655318 104395672143467606 109711080647625761)))) (.seq (.seq (.seq (.w4 177966881311888710 53972850457087023 104364696779686046 295200521904392282) (.w4 193027506334010554 57354205253537610 87613010055988750 236513277147684970)) (.seq (.w4 195276935319849474 70304373540066818 86064845068014690 226946825751042950) (.w4 37507874240405154 128422960272441358 53269287524040854 89441931701984846))) (.seq (.seq (.w4 295200805380097550 198375487865427042 192745885198652930 117871557193569646) (.w4 236513277010316562 70304334812613122 89481033236682018 251289996030314501)) (.seq (.w4 126878713464954302 126772842439967138 34974406202164233 4855612999532566) (.seq (.w4 128286139911576718 89440286641161690 128147292311063906 235107933676702210) (.w4 295200401719366670 198373086978706706 291962064982709762 235141361474803046)))))) (.seq (.seq (.seq (.seq (.w4 183740756251705721 57356576150588602 235106177194985422 183734330806015563) (.w4 291962064982707386 15270151751307082 50456131298332578 37788026365613642)) (.seq (.w4 118859520059443862 114636287325181142 291962064982709714 235106177102583154) (.w4 194852729863998194 114917590360331590 218361370877662795 55102049035293774))) (.seq (.seq (.w4 114918007021569562 114636291510964158 137720542330816094 240314837495028250) (.w4 182788544747217094 34698106652792865 224547730005233190 54817399979311106)) (.seq (.w4 75229923546438798 182891301898099962 200767758884998726 180782816549082134) (.w4 114636291620146382 198375535187660054 291962064982709762 118575536743977958)))) (.seq (.seq (.seq (.w4 120934814825781786 280286673189279782 197950870278575066 21746950628906498) (.w4 275916999119667346 55101632336694578 141798867297437210 219909500386874306)) (.seq (.w4 137715139371406550 70304420770944466 219061617015758954 47225155267169650) (.w4 121811987734397654 221282246100194326 15273511564413754 253257245591281234))) (.seq (.seq (.w4 91268418064946250 34693472359615122 285629642508665906 118859519983951522) (.w4 114918007014888666 177966881373230094 117732512068996302 198094012891729082)) (.seq (.w4 291962064982709762 118575536744371570 272792772449475098 98590611598018746) (.seq (.w4 54961710843238110 114918007021574206 183741799907528638 198234806289241554) (.w4 137720542330816094 55664881877490202 261000771065944574 116319974613913110))))))) (.seq (.seq (.seq (.seq (.seq (.w4 198375530891387078 57354205363246594 98692605288974286 234124776993524646) (.w4 126877244586139210 257197908145799998 135604291731784090 295203008850498638)) (.seq (.w4 196543400848725094 57356576150984186 235106177194985422 68897465736465750) (.w4 219908271949810326 191619817909585966 183597484677729474 197953275400361062))) (.seq (.seq (.w4 57356576150984190 235106177194985422 218360486181636143 178249464390161734) (.w4 254917049822810046 33288305340779702 275916178898754386 206821309025289150)) (.seq (.w4 4996182984295466 127586382270365834 240312197168303458 180501272855249274) (.w4 117732516363965458 70300125817015482 118575536731791466 200765697257052698)))) (.seq (.seq (.seq (.w4 260860587629254391 100137920618109138 98727371755161094 96197163756617886) (.w4 128569431554858126 295200522036252002 196684138398553174 70300125817411066)) (.seq (.w4 73679693792220526 68894580592151898 242886630657824502 55101662393079741) (.w4 194857716320898986 177966881311888710 298684441550984294 260159455833427126))) (.seq (.seq (.w4 126882355553438094 41312979269257962 128285156260257358 242846841974099526) (.w4 180920289888765862 178390206173484358 183178849954107326 196543400848725090)) (.seq (.w4 291962064982709754 193027347416159602 120267358652927818 68897465742104138) (.seq (.w4 219908272064629398 191619817909589066 291965350711332034 70304416488035426) (.w4 51865434727452490 182788939964941754 140497665016534737 114918007043460490)))))) (.seq (.seq (.seq (.seq (.w4 51867341671302586 70302578245965558 104922994301703270 101549465961564918) (.w4 6829640309606586 5277657961268030 128423398597918858 68897664303959614)) (.seq (.w4 51581859462977414 200765697381041602 114634277176680646 57356576150984186) (.w4 118575536836773838 111679519007808026 156008259756820054 158264105428521310))) (.seq (.seq (.w4 191056000346296718 162486354635854278 165160263838667302 166286107912376690) (.w4 167974901939376442 169945179533152526 171352507174031582 172759843403927738)) (.seq (.w4 174307917122703510 175293049477468274 176559656809074778 177263318482096194) (.seq (.w4 177685505177751590 65237918400712718 177826989885163322 33291870023780998) (.w4 144331746837995666 142923293982920702 142078834691739606 142502533215097798))))) (.seq (.seq (.seq (.w4 166709063407182022 173042349179605790 192745022039987546 180923438094161402) (.w4 34696985808670818 115337990385377206 107595268020573698 194852729863998098)) (.seq (.w4 95355079478940998 187819905753881114 291965522561010882 352739413791234) (.w4 137715259712537650 178247621910531350 94752410675123710 107174996950976318))) (.seq (.seq (.w4 117732426155756946 57356576150984190 219905235582525546 183594199078737110) (.w4 55102083296729626 191619822211106330 5140425331511230 118861229234651146)) (.seq (.w4 22736505932844874 121811987710018238 136554240949816690 295197017130992042) (.seq (.w4 121809913339352811 4404346346605938 111678927320318386 280285006693341118) (.w4 27514335839978306 55098737520347794 275918755812148274 219941137231975842))))))))
def a21 : List (Nat × Nat) := [(910,8634085085594394394643),(741,89728082626431462296529059878597664872),(779,732330194082365609211447022870786374352915),(1670,1008919026069667859),(1556,61149356059823507692507504482407571472),(1799,326701979715986858182789117208831348334608),(102,596749063504985920056099864595),(1460,4746648410481400457044441717874707),(1002,348488028209974901823221657747525366415379),(1505,4746648410481400308424550879068179),(1426,923316547215425555),(1562,2019414624598884954797681955578589232095836841888172757599584544656073328809369356166343700889608)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 191619817909590121 295202312943504578 197953275400361058 291962064982709758) (.w4 118575536744371570 109675734228081178 54818916241835838 68475314379361002)) (.seq (.w4 5277670852073778 288023197779034238 183597570556103798 198375530891381946) (.w4 291962064982709762 118575536744371570 235104910092211786 199921177871158391))) (.seq (.seq (.w4 42576090431817230 226940452019706114 37507874240405154 70392366956938) (.w4 4855613004385858 127582448060925422 120267401612037474 240312197081404494)) (.seq (.w4 183738394107642234 198375530891381946 291962064982709762 137717523082843506) (.w4 13340922375117338 185703556223536709 13305738003023822 213852277947272311)))) (.seq (.seq (.seq (.w4 128566369319324718 182892036387573322 183592459498097782 197953275400361062) (.w4 70300125817280006 235105592935784554 227185897710229066 180921930396664454)) (.seq (.w4 112278775373173722 118297798232317417 54820256243193598 68472213430148058) (.w4 492819586292018 4996341897953286 127581932664848522 119283811151580514))) (.seq (.seq (.w4 114636287220847562 193168252413482450 137717514492515302 13305819639385386) (.w4 291961669976791726 288063463156287438 236513242618334781 183741580868783450)) (.seq (.w4 291962064982707386 13305738003025738 10910726632153083 107460633767905766) (.seq (.w4 203439374561381710 54538519172942910 191617107701859886 141798480735440066) (.w4 98907197798552514 185002613263636117 98875848947862166 37506749209581874)))))) (.seq (.seq (.seq (.seq (.w4 5277657961267814 120544332397609098 185703556224323146 177966881311888710) (.w4 196543400910069958 198234806289241558 192745885210707550 200765645777081710)) (.seq (.w4 235110764012312062 41026276228440170 775200835444386 40602913572061186) (.w4 120545573653257806 235107555719584322 193027592234664314 57354729310197094))) (.seq (.seq (.w4 295205791841716174 24003774533964902 295198155462348118 227932331758224043) (.w4 23999721104410814 68191142343543914 114774254350829446 104640137322635370)) (.seq (.w4 54537488333342238 141798867297437194 181486538296331458 180501259981102374) (.w4 119280465420684594 34273729549372206 187818389703564982 71040840244073558)))) (.seq (.seq (.seq (.w4 36522943886328833 70383801926546 117587092819608418 4433370576259610) (.w4 31033662055845138 30337095648972047 4855595819663366 30337095648968843)) (.seq (.w4 36522497067253766 30337095648968847 27233539367960582 125474624256901983) (.w4 7107859613814394 103661391494323702 291963332073037934 295197652796902582))) (.seq (.seq (.w4 103693934572406230 133211861747435225 5700385828572594 30329747040573846) (.w4 114349361973888002 14988690690343042 71005763018489934 298442285864649678)) (.seq (.w4 54396703607033682 90289109771557522 187820124643329558 177966881311888710) (.seq (.w4 117735316446581966 295202471851918030 67774126774454243 117732499181078434) (.w4 36099339734255523 4997106516951166 34270525517791370 41737575464640726))))))) (.seq (.seq (.seq (.seq (.seq (.w4 275493717255717582 68753963189865746 295804025015308058 11189053597352317) (.w4 242570198748692482 295761908512260786 68753963178459562 288583802693688010)) (.seq (.w4 116187706713117642 118858536361727074 54959670745040638 194852738454194794) (.w4 141798867326667970 41734384221230018 136023553551703702 225920437226509398))) (.seq (.seq (.w4 36241438812474702 108868889032983406 295198155394976938 11758390069731647) (.w4 4574378647555294 294778369477116790 117023739235082558 5419237488657146)) (.seq (.w4 493004310774814 43559573348483090 52425176322737346 137995274237316934) (.w4 291964070702548418 55104454136761574 194852712683603482 141798867326667970)))) (.seq (.seq (.seq (.w4 41734384221230166 275499507067855046 180921668548760514 58865038383453134) (.w4 114810108758132930 50314758085084073 634867064701982 42996631984996358)) (.seq (.w4 52292517495243970 115195354460131142 217936117476297986 68616966861686618) (.w4 291963439487197370 59467316275778658 54959670745040638 226237198357432938))) (.seq (.seq (.w4 183175852086205074 194852721273801222 141796526537250010 295198155394979022) (.w4 177970961603042598 178390287781532682 243518481379691794 262125587702057318)) (.seq (.w4 55100777645410154 141798867297437210 50280506857690050 33569548137465250) (.seq (.w4 115196264917044230 134897662187345970 180502836165024522 183600963576599570) (.w4 62983348371000506 93803213224871798 239331003159610918 54820007119361550)))))) (.seq (.seq (.seq (.seq (.w4 114918007021569554 120125165225971646 4997763636726574 243831398692488050) (.w4 138002215068173262 295198155453699290 61539505928740502 918558276782398)) (.seq (.w4 128992696287166590 66781529638377114 276620579215835274 56092799147778338) (.w4 54396703648188134 196968173264902802 194852721273801222 141796526537250010))) (.seq (.seq (.w4 51863038091269058 183177282238218318 56122666478411974 500748117934937) (.w4 50315209060450310 241297999471117630 32866032557557594 34270525459470718)) (.seq (.w4 114636287322164430 55100777596654806 55241154336458266 196968177522514206) (.seq (.w4 194852721273801222 141796526537250010 41732331226469314 243831398692488642) (.w4 117735316682642518 54819354205788543 54959670774269458 276621111976691115))))) (.seq (.seq (.seq (.w4 198659874775434666 54820007106516446 191619822211106322 187397396863323330) (.w4 299559800924898754 114496597641207842 5422587341506470 211125591801922)) (.seq (.w4 267191433795673550 56088087454352246 51869205602697294 275499506862202150) (.w4 180501272852763670 183601062525340878 118858536361725202 55100777596652274))) (.seq (.seq (.w4 55241154336458266 196968177484503326 54678187199894614 114918007015019938) (.w4 51902667745726398 14995231928025209 115200392413384062 180782812194997162)) (.seq (.w4 183601062525340878 226241239976840466 183175272212665670 27520061105706202) (.seq (.w4 37788026392346770 38069509933965294 192182935302512290 287427894846756202) (.w4 221457156597451438 139549992432633302 206279898 0))))))))
def a22 : List (Nat × Nat) := [(797,10425619099239912054107857828044819),(814,112709538676755),(170,2141045784734813056428815491593638738275835923),(835,6981970311987675487735567711323318337122597865625624874485529251220648676124753272846),(34,5537607886342019990030423471317006),(35,7160200654634153623946203574198286),(215,6511163547317300170379891533045774),(736,96803784698335276233817874011689377316302577231096322319976819788158716764173),(488,34231779184090853216599404076261965843),(2101,37222562565969447172184963342101905427),(815,990424876772970354246736265356),(1730,1257823553364426094993284276411),(362,7849889271722400642905941877186694),(368,71031992884225579780669459),(2042,5132034005432093651977552020766739),(1573,263419230856093265911599660450533062383199082734944275)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 100698796231170197 353160341429938 118854391868490802 276587423283749062) (.w4 241296513349785910 178810052207120130 114636287322166238 55100777596654806)) (.seq (.w4 55241154336458266 191620994662733218 187819768275865534 37788026381079758) (.w4 38069509933965294 192182935302512290 36348530538911082 33011382811034590))) (.seq (.seq (.w4 183175358148059182 98589932809948434 55383064314709534 61827788426249762) (.w4 23155390687938214 135182453086559438 68334701578098562 287600568683667222)) (.seq (.w4 21745065116369094 37789177412386834 193168084905041570 178953173248054614) (.w4 114636287322164430 67204072798229718 54537673016935966 55241154336458250)))) (.seq (.seq (.seq (.w4 198657023087810846 54820007106516446 191619822211106322 187397396863323330) (.w4 226238628788344331 54820007196169422 191619822211106322 177966881375456450)) (.seq (.w4 117164648623939279 110416511848615674 68189381406952942 195803112788402282) (.w4 190072787763530138 164316010705916418 165864032885871090 166990860506698182))) (.seq (.seq (.w4 169100917811122606 170367499373449590 171774818423738686 173322883552055570) (.w4 173885799147442406 228631582633560262 69040849918561914 183736336709258734)) (.seq (.w4 187397474211664498 55101146969606222 54538828376901146 191619822211106314) (.seq (.w4 161218299917569982 295201080169925426 161255567295975194 66082755592785657) (.w4 161218308400283702 149397420317151434 147145551781630082 145597392163639374)))))) (.seq (.seq (.seq (.seq (.w4 143908482171867166 4433370603392182 93097932452466662 142641806050921846) (.w4 178107627415605198 178248377834213314 147566755063336142 55102083294889846)) (.seq (.w4 196968177559864858 144613286381294262 54678187199896210 141798867290887586) (.w4 187397246573808834 106614185958773810 267612404988713606 633359539830790))) (.seq (.seq (.w4 43276792727405782 53700360540068262 177968427637608218 178390287781532682) (.w4 117735316665336686 198514443094003526 204140823151088726 133912727357948450)) (.seq (.w4 117166654255071994 174584895168649266 177123517295563642 199641549793596334) (.w4 32440835254457278 494035087066142 43276779816943634 231026237204792534)))) (.seq (.seq (.seq (.w4 180785745600643950 114636287322164430 67204072862323618 55383064314709534) (.w4 198658268616132130 54678187199895006 114918007015019938 175010320382103486)) (.seq (.w4 192466527756553010 180921668548760514 117735316446319566 138001574988546478) (.w4 136031791374208854 211635750278230 117025689066216870 121248651296447914))) (.seq (.seq (.w4 175016062668442698 106617115085308334 295205791863474994 55102049023102138) (.w4 226239019553457690 187397697511036230 192466527772282710 118858317377379990)) (.seq (.w4 136026375401706518 37225315951154262 32863679103174014 119984251647492786) (.seq (.w4 50877260413371878 296886425342248298 88034642723933518 292102673671982338) (.w4 178953173262731002 67205649212443854 239325776184282166 90289109771689734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 187820124643329558 187396293031695686 125469092387951662 262549935712048170) (.w4 180501260058432862 117732353048775986 198515817353775958 5286162000289903)) (.seq (.w4 27654922904731714 31035058063737610 121246039857889706 241301972299353850) (.w4 291963439590868826 187676939143684294 54959670745040638 226237198357432938))) (.seq (.seq (.w4 90289109771688594 187820124643329558 187396293031695686 181623350257586006) (.w4 262551374553484246 180501260058432862 117732353048775986 117172431064965231)) (.seq (.w4 62842988726517838 114639594282485638 239325776184280950 54820007119361550) (.w4 191619822211106322 125473189749787842 70791808881706 43276792727409806)))) (.seq (.seq (.seq (.w4 192466527756424822 180921668548760514 275494898352198606 15132533485407506) (.w4 136031791461371718 22736505682236502 66224352101732090 43276792727404862)) (.seq (.w4 41447652058404470 115335993329389382 114636287325184106 55100777596654806) (.w4 55241154336458266 196968177522514206 194852721273801222 141796526537250010))) (.seq (.seq (.w4 192466527756424398 118858317377379990 136026375401706518 21575324855374934) (.w4 134903254192029698 117166645669462706 109145265961766382 111396838299600782)) (.seq (.w4 178953173310832826 109989355883926538 198659492522296862 54678187199895006) (.seq (.w4 114918007015019938 138139563735453630 34519269671244886 42862757854381026) (.w4 137579048901346166 121245429983939678 106615951149047994 115339888760917786)))))) (.seq (.seq (.seq (.seq (.w4 187676939247624298 183175852086204702 194852721273801222 141796526537250010) (.w4 192466527772284110 118858317377379990 106647424707531798 30896085644157185)) (.seq (.w4 276623298013236314 68331390044540742 77901526533080998 262549038046190938) (.w4 180926448807908702 183741701125641166 118858536361725202 54959670784886646))) (.seq (.seq (.w4 279435977545943822 90288688863319566 187820124643329558 177966881311888710) (.w4 276592877906498766 192497292608739174 118574711994915725 291968387378648414)) (.seq (.w4 198652642049592050 54820007106516446 191619822211106322 187397396863323330) (.w4 6975282624139138 118861229234913298 279440169561167218 276621154972636511)))) (.seq (.seq (.seq (.w4 1873214662317142 276482311476943810 217934996471873658 294776758975004858) (.w4 178249902499765942 183601062525340878 98592338038557970 54959670745040638)) (.seq (.w4 226237198357432938 90288688863319566 187820124643329558 177966881311888710) (.w4 198514490259739854 352000527368262 633531566326834 193165830124536890))) (.seq (.seq (.w4 198694677022840150 279999906763709785 633531566331406 192889148204450874) (.w4 198518755161740658 114636274437264862 55100777648690382 54678187199890970)) (.seq (.w4 141798867290887586 179478238427419586 493446685464578 177963389422206982) (.seq (.w4 265508166304109578 297593630436690594 55102207863492418 177966881386333722) (.w4 277190830 0 0 0))))))))
def a23 : List (Nat × Nat) := [(1971,77078356138430623559294995),(1290,37782658542144951169556499),(791,328071252348213114763585980345472468394003),(1965,304929891016727866532783323451572932050963),(641,1058459175887306771),(194,6511247732680838875885556476542995),(2114,3855431984263988239938165840859169853352519570786326343557844880983549074463112036371)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 183597781076877577 133211604105497794 27374259882885602 52425176230986902) (.w4 114633439744954182 295197653043844314 125441369449369370 94790815191728770)) (.seq (.w4 223282935292431346 52425549990011146 95212503780885654 194852729863997994) (.w4 90568170957508542 187679288526834378 136023244311434338 277047335855530182))) (.seq (.seq (.w4 291965651333745158 125468160409765331 134898791809483454 107596702601512438) (.w4 223285658297372482 138136978276818218 178811130055427538 117735917871502302)) (.seq (.w4 91552800722980146 141798965951399454 97181999630586818 183597781076875438) (.w4 277047335855525058 291965651333745158 42996799515037467 192604778510357486)))) (.seq (.seq (.seq (.w4 31601216165315374 180501264262562226 50883788623942670 14566650041538822) (.w4 207664823536520374 134898791725338094 95779963490732678 117735917871502350)) (.seq (.w4 54959670767454866 117873077615793570 191620874387130894 137574401879119062) (.w4 187817676719068246 207696103747559530 223424591816758869 209493513244053114))) (.seq (.seq (.w4 91974042641700622 117728504619011446 55101520652338842 177966881386333722) (.w4 191620874380971286 136026289507210454 277047335855522966 291965651333745158)) (.seq (.w4 50876835071893702 25547683301105310 62561307658358494 90990220245274362) (.seq (.w4 189368052380928646 223282935315241654 31599760256731046 115339888759215058) (.w4 114634277176156358 91552521550105330 94506900666648438 141798965950875150)))))) (.seq (.seq (.seq (.seq (.w4 97181999630586818 183597781076875438 90292008864517314 32868389387079450) (.w4 62558279694753058 120264395103341942 118014016921210690 262693336082620698)) (.seq (.w4 138136978276813242 137575045982651346 115339888760918982 95214629791932614) (.w4 54959670784887338 93803230405266190 141798965951661606 277044509821965250))) (.seq (.seq (.w4 117730506310356154 191620874387131698 187817685221971158 251818750528135274) (.w4 22595649208393322 178530935177940746 238664604738458586 213994428399944829)) (.seq (.w4 238624579899694178 220187410482662386 117735917871502346 194852729863998098) (.w4 277044509804662718 90289882952699066 114917762201752902 193027347403969754)))) (.seq (.seq (.seq (.w4 27515495415218246 353087145443554 118857007503574066 52567047608244863) (.w4 217516769848623459 277857625497867226 217513956644422358 220191082759130098)) (.seq (.w4 55101632511410530 177966881386333722 291963418102008334 187679288403892398) (.w4 21749673691780194 37788026400998422 238659223106559650 136625184084004645))) (.seq (.seq (.w4 33293119754145257 180782812254507986 33847608890035430 285248124842737674) (.w4 285211115276930537 222864566704999606 95355427415067634 178532786222995658)) (.seq (.w4 95212503887451098 54959670767716898 117873077615793570 291963418102008334) (.seq (.w4 187679288403892398 21749673691780194 37788026368230602 238659223106559650) (.w4 135460586329801297 295202343042750310 115903675118226730 109285719981100290))))))) (.seq (.seq (.seq (.seq (.seq (.w4 136870340698119010 244254079431937846 33426160754434194 279294656002198818) (.w4 180501290035121450 109989411697527830 141798965951399454 114639138992886722)) (.seq (.w4 36803516957005158 37788026405323714 238621461754093218 180780931001950134) (.w4 97184748409654478 183597781076875438 90292008864517314 115898075446546219))) (.seq (.seq (.w4 95778713539514118 140389924664970034 295205791901619162 54959670775974546) (.w4 90570004874859938 222303815843775082 183597781076871686 180784757883079874)) (.seq (.w4 275916999119668558 180925323508518726 126596864738362703 188800356446705810) (.w4 223282935323626342 180782812254507986 95212409232892010 54959670767716898)))) (.seq (.seq (.seq (.w4 117873077615793570 352876667931150 118857007503574066 90289882954010410) (.w4 114917762201752902 136417265800123610 244289263905998158 88038701363564293)) (.seq (.w4 202314449787748726 107172059140917290 295201166185401190 54959670767717650) (.w4 277047176945669538 191620874387131578 187817685221971158 193027347321135210))) (.seq (.seq (.w4 37788026386449610 238624038734470818 120021347222490922 140949056346199373) (.w4 119985522899487590 54959670767722694 177966881383323042 277044509748694210)) (.seq (.w4 291965651333745158 275916999119668426 244257193268416326 137011078300474143) (.seq (.w4 238624579999698726 55101520674103402 191619822211106330 117871153504128958) (.w4 4686804762692110 21040471408967770 73538397943303390 100425206802093018)))))) (.seq (.seq (.seq (.seq (.w4 21749824088508970 275916999119667346 107597943864364870 187680224707022114) (.w4 54959670771127394 177966881383323042 114633439744953538 4680164931081434)) (.seq (.w4 221172680248590426 114490176579505802 25544496418330682 140811991099448698) (.w4 91277270058865618 192745885252001474 118293142469935330 183597781105445390))) (.seq (.seq (.w4 194852729863998098 177966881383322842 115202544212577474 352876828623786) (.w4 118857007503574066 40427001538481426 213999152865938742 117735917908197522)) (.seq (.w4 36808743932072934 37788026398770378 21079066109222562 52285039933195273) (.w4 36808739637101142 137579315185909770 63508434902125874 189365862092051590)))) (.seq (.seq (.seq (.w4 25545295186297426 126034554791462642 295202398877455322 114639138993800994) (.w4 32869485668272842 51727746557086706 37788026395099734 90568772197883554)) (.seq (.w4 95214513832007854 187820124643591710 114917590360331590 124591996818229766) (.w4 3029848359114894 255657441035750710 118290861963674774 118571976085149810))) (.seq (.seq (.w4 295200401717007302 54959670767455506 117873077615793570 291963418102008334) (.w4 187679288403892398 192745722043503714 3590122394817902 137579315185909770)) (.seq (.w4 120266434054163762 23300414577509502 125897966185155838 94790828076630742) (.seq (.w4 95779963490730930 178529771159358258 180782812253983706 95212233139232966) (.w4 141798965951399454 114639138992886722 187679288526834378 166040674))))))))
def a24 : List (Nat × Nat) := [(977,1058458617206013971),(88,8855301917436063522835),(1695,1058458625259077651),(25,8670893022392598396947),(1266,681866151975948016236426209604450771707298857082791356658831366184600099893805075)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291965651334009801 192745859542354438 33847608655282246 275916999119668358) (.w4 192353071842004806 140811965259519985 112526083850047250 240594372133457034)) (.seq (.w4 68897814604355518 183178849967475246 67204944654568178 54538660859414046) (.w4 177966881386333706 51161575526042126 137579315185909770 3589864774376062))) (.seq (.seq (.w4 117730506310358030 222297828639575346 114917762201752902 180780059285853402) (.w4 121670365702427995 213999152866594102 117735917833356730 194852729863997082)) (.seq (.w4 114917590360331590 187817676545138370 2468796773376106 353087121327306) (.w4 118857007503574066 215646261178335334 126034241312064214 62561307731103238)))) (.seq (.seq (.seq (.w4 112948296391006354 119140062947118066 223282935315241654 192319021315983270) (.w4 178529169736664026 115339888760919002 95211919667568838 55100777623259682)) (.seq (.w4 54396703637177882 90570004874859938 117876363240480450 191620874387131666) (.w4 187817685221971158 51158319766904938 137579315185909770 264060275043274034))) (.seq (.seq (.w4 140809504313380170 54959670783841494 194852712683604922 177966881383322842) (.w4 117343551075060930 108301034275145757 116187706801720098 100419520209428678)) (.seq (.w4 194852729863997478 177966881383322842 228032981313850562 141660732478654862) (.seq (.w4 295199946380088822 120260426505456662 55101632320834546 177966881386333722) (.w4 33852874275753162 118290879290608902 34411439216329738 117871166391656374)))))) (.seq (.seq (.seq (.seq (.w4 97187759251592206 183597781076875438 51161669867736258 37788026411227774) (.w4 277045373055475362 291965651333745158 184723715409610243 87618184487733774)) (.seq (.w4 187396250105613158 54959670784890070 93803230405266190 187820124643853862) (.w4 114917590360331590 112523943934006738 223282935315237734 98592608600131494))) (.seq (.seq (.w4 194852729863997994 90568170957508542 187679288526834378 98627526705878114) (.w4 135324951253811793 27099768361387350 140105576359723442 119562129481600346)) (.seq (.w4 262688766237416086 102671268454407806 178953173330497414 90567930362273990) (.w4 193027351711522498 37788026400997994 275916990529471778 54116573007908678)))) (.seq (.seq (.seq (.w4 187680224713184386 54959670767719522 141798867290887586 238621972834096066) (.w4 46276359313230342 114491856091287053 221312833793755782 98588021697612438)) (.seq (.w4 238621972899104258 275916999119667426 90571357748006726 91271055158742294) (.w4 194852729863998098 191619817909587250 180782760655393746 183600963634925502))) (.seq (.seq (.w4 127971289806474514 296150758747215190 117732499034807702 239578523422098126) (.w4 121252108765568402 117732499089458034 85500087966799231 24003864650419694)) (.seq (.w4 180501272855256358 235389644975312174 141798867290754242 279998004148507586) (.seq (.w4 275494907083951954 26783432438910226 27522805448901898 70379528848406) (.w4 181204994514551594 193593471200206222 111820141666962682 276486202753617130))))))) (.seq (.seq (.seq (.seq (.seq (.w4 185565997178360842 198938506482484758 104640283455458606 120125392744678942) (.w4 41737210183746254 117735316439638214 184301356799560354 127725466346787962)) (.seq (.w4 177966881424086102 28258778304679106 117023739321454281 15130115394312942) (.w4 184301438301703486 55102207863491882 25266045095839258 275494907174127062))) (.seq (.seq (.w4 137996030332570898 235389039293175434 191617597402320830 266495364683240662) (.w4 235389644975314454 54959670779909334 194852747044391694 177966881383321134)) (.seq (.w4 276482388870761666 266635634096706646 4580155497843586 14988690690868062) (.w4 118011216629792846 296187591363075478 199079248400027386 187680624243710238)))) (.seq (.seq (.seq (.w4 54959670779906126 141798867234919842 52566222954369986 34278587147296534) (.w4 276481886212660886 2751692406887510 56369343486434706 56685616345843274)) (.seq (.w4 50174016300057337 353392090874638 179518755994664962 56650668274291742) (.w4 116322946657488718 90995717814684854 185565997074551770 198938506482484758))) (.seq (.seq (.w4 104641108089179438 55664715385079326 25266045095839274 295198155543872982) (.w4 95775453822518222 141800202969749130 187679288426828738 116890921636664438)) (.seq (.w4 184336515401851106 5700085203144113 202733453659937518 4997106406195330) (.seq (.w4 121245429983936650 184299342417826950 291968357332223734 54959670742289706) (.w4 279998837276743074 275494679555015842 203018038257192210 141800203021389358)))))) (.seq (.seq (.seq (.seq (.w4 187679288426828738 296745580714828003 101686814875258290 50176979896834326) (.w4 50739435833197974 71187161351422 15130222915945226 34272501415611710)) (.seq (.w4 291968327120127138 226239135446535442 108866174800959114 194852729863998634) (.w4 177966881383321134 295197652883803330 275534407988348374 36105799387513869))) (.seq (.seq (.w4 120123064987358230 275916531235854371 21604349282944234 33566923912445962) (.w4 178390227707827222 194852729863997518 141798867286560302 179235086370149314)) (.seq (.w4 192181165845058922 275916531235849155 21604349282944230 36522497067253766) (.seq (.w4 125749978815862898 178390227707827222 118715664336229386 187680624243710238) (.w4 194852729863997518 177966881383321134 52574460618149058 179235086433722134))))) (.seq (.seq (.seq (.w4 192181165845058922 50877432222817942 193162892335847738 178953173368246018) (.w4 203020731223053262 191619817841695266 25266277008347070 183178385980858566)) (.seq (.w4 193205794705184086 178670014614805733 67626301425161170 13690559486691710) (.w4 182466709869756674 275917381418156794 13863787259036438 37084330329702662))) (.seq (.seq (.w4 178390201805112334 118718151064358118 52574460618149206 129237635216774502) (.w4 261279763581175986 212978979042558714 129271478387411154 19914970948112082)) (.seq (.w4 87751664444539447 18366850243563238 125756919477633026 111820188843316182) (.seq (.w4 186836414081338602 115339987548705970 54822914735546474 64253567779538450) (.w4 54959670745041822 62621986 0 0))))))))
def a25 : List (Nat × Nat) := [(1312,139639676980648580121993358),(1333,129206373842963),(907,113263120769043),(1957,4178683991801476486242449957847059),(1544,11693429345708521170839296926897082529072732700691),(1372,337594339764831811282809550113526241296403),(1269,280417928271221244651572741515100480077843),(893,4594297913210580880382556824578517449681633299),(1265,2575997428392031130611025228884627654120308755),(141,596215584784993990138307522190012609667091),(477,38006710612471809062770434082784763395085807819609246379096825008151451398249198423879947084907151379)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 194852747044390773 279998837528134350 127725466261984618 114917590360332834) (.w4 276481886277801286 275499498363360342 242704631312844663 55101920107626922)) (.seq (.w4 191617988260070938 276482302880583614 50877432150332502 19774297891215674) (.seq (.w4 78327260715486930 92820082399710850 193165615327682250 178953173368246018) (.w4 54678187288630222 108864070233036306 194852729863998366 95777330515608270)))) (.seq (.seq (.w4 139549657261870286 226244057625204054 187676947781850762 127724701800666438) (.seq (.w4 13692616933839958 178108860193374714 206956012124046074 44967175891132066) (.w4 70388084442154 118431698144134174 193165469148711558 276481886165601486))) (.seq (.w4 291965436644758550 226239135446535398 194852729863998098 52574460618149206) (.seq (.w4 192886609915617046 275499498363357858 235389039293175434 191617597402320830) (.w4 107037754557437142 22592354884062026 33710702268325658 242561067731845602))))) (.seq (.seq (.seq (.w4 271976508564243194 119282002864578110 192181298898473958 279998004078517910) (.seq (.w4 117735917871502346 187680624243707178 54959670788688918 191619680414668194) (.w4 120122953317814206 62560444300561579 4574013585557386 121249325507870858))) (.seq (.w4 92822015118215354 101267454275423514 295205791846042746 198793370947753114) (.seq (.w4 104640283455460886 192182986782606878 183173738966354594 114917590360332834) (.w4 255053475173045574 226379555097611378 128987632587180874 14566783276748410)))) (.seq (.seq (.w4 183738393941049778 55102048917985826 54396703647532570 141798867234919842) (.seq (.w4 183174052416918466 184019894634057339 82403639901721711 232432048795093426) (.w4 120123065093134322 133211595419064307 137855791044955078 37085429950781426))) (.seq (.w4 43558259089015278 178531055425356998 119842182660428766 42402617718670742) (.seq (.w4 28504896932480202 177968075372961062 178495799079277518 119841950788949038) (.w4 199079244105450902 55102049059015982 54396703648187930 194852747044391202)))))) (.seq (.seq (.seq (.seq (.w4 127725466261982550 114917590360332834 71917254677830 64255100926235790) (.w4 295198155315023698 117732773957668010 255090118812009327 72974812315982074)) (.seq (.w4 62701104498412766 134900969328806882 291963495177192154 183738394107645158) (.seq (.w4 55100966617942358 54396703647532570 203018038257194402 141800203021389358) (.w4 187679288426828738 117165554664901891 34273789689798322 183178849967342754)))) (.seq (.seq (.w4 84661022061857962 32968803639823482 8234180508457994 37125029607310366) (.seq (.w4 275917295495873097 37084347529495610 130675803888353578 277326053408312702) (.w4 119278451006839002 117735917869798362 198793370947753114 235389644975314454))) (.seq (.w4 55101920100685014 191617988260070938 114071241318535102 41732923928022846) (.seq (.w4 56508728016014459 15270462128852610 54959670752120042 191619680414668194) (.w4 74840666439487422 275917295482241609 178953173219869738 255653279061939167))))) (.seq (.seq (.seq (.w4 178947718631195826 73398145798707130 127725217115866654 114917590360331590) (.seq (.w4 41310642752656742 129233460499521202 228490862149175282 80294832399648030) (.w4 139408266918168806 224976299098180722 83671973800774474 84656865626753358))) (.seq (.w4 178390287779695022 183601062361636970 226241579358032998 55100966617942358) (.seq (.w4 54539000177427994 193027351713482250 203018085501833022 141800203021389358) (.w4 187679288426828738 135179137140296355 295200311614180002 139544700950090838)))) (.seq (.seq (.w4 33004050299323554 7671217499085834 178951425269760002 135181190169428694) (.seq (.w4 101261668904672970 120261779412426418 139547101841656954 180499309925568318) (.w4 118574926954435602 198793370947753114 235389644975314454 55101920100685014))) (.seq (.w4 183173738958751258 114917590360331590 242704631312585667 119280611389407658) (.seq (.w4 242561144960488535 118011216625864054 291967313605369338 104644187540622654) (.w4 226241458964596254 187676947781850762 3267 0)))))))
def a26 : List (Nat × Nat) := [(819,39216911622366719552784152116251189267),(1307,990413996366730285095660404752),(1532,12093147081847179805258127921072755752506560961489436859983982589661937683),(1275,2676263668834710917333513566063726057383919635),(243,1257823553364354029152103784572),(1271,1272658580121784794436767965203),(293,23112671048257253286134483912494992898089051086867),(1264,62267243447248952320327699),(1301,82417024383756785744879808743670669331),(816,3658118554332816696374444886331452633806192848972870944242745268240182499455382290451)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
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

def outDec (w : Nat) : Nat := (List.range 33).foldl (fun m j => let t := (w >>> (13*j)) &&& 8191; if t=0 then m else m ||| (1 <<< (t-1))) 0
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x281e5038a06940c28165028a049408280e5018a02940428065008a00940027fe4ff89fe93fc27f64fe89fc93f8214030d05ee0aa6151c2a0053b8a6314c4297452e099c1324257046b088f10e421bc329864c0c6018a42fd05d70b6616b02b5853c0a76144822883c906d20c0418002cc0472017c00b0014 else 0x289e5138a26944c28965128a249448288e5118a22944428865108a209440287e50f8a1e943c287650e8a1c9438286e50d8a1a9434286650c8a189430285e50b8a16942c285650a8a149428284e5098a12942428465088a109420283e5078a0e941c28365068a0c9418282e5058a0a941428265048a089410) else (if page < 3 then 0x291e5238a46948c29165228a449488290e5218a42948429065208a40948028fe51f8a3e947c28f651e8a3c947828ee51d8a3a947428e651c8a38947028de51b8a36946c28d651a8a34946828ce5198a32946428c65188a30946028be5178a2e945c28b65168a2c945828ae5158a2a945428a65148a289450 else (if page < 4 then 0x299e5338a6694cc29965328a6494c8298e5318a6294c429865308a6094c0297e52f8a5e94bc297652e8a5c94b8296e52d8a5a94b4296652c8a5894b0295e52b8a5694ac295652a8a5494a8294e5298a5294a429465288a5094a0293e5278a4e949c29365268a4c9498292e5258a4a949429265248a489490 else 0x2a1e5438a86950c2a165428a8495082a0e5418a8295042a065408a80950029fe53f8a7e94fc29f653e8a7c94f829ee53d8a7a94f429e653c8a7894f029de53b8a7694ec29d653a8a7494e829ce5398a7294e429c65388a7094e029be5378a6e94dc29b65368a6c94d829ae5358a6a94d429a65348a6894d0))) else (if page < 8 then (if page < 6 then 0x2a9e5538aa6954c2a965528aa495482a8e5518aa295442a865508aa095402a7e54f8a9e953c2a7654e8a9c95382a6e54d8a9a95342a6654c8a9895302a5e54b8a96952c2a5654a8a9495282a4e5498a9295242a465488a9095202a3e5478a8e951c2a365468a8c95182a2e5458a8a95142a265448a889510 else (if page < 7 then 0x2b1e5638ac6958c2b165628ac495882b0e5618ac295842b065608ac095802afe55f8abe957c2af655e8abc95782aee55d8aba95742ae655c8ab895702ade55b8ab6956c2ad655a8ab495682ace5598ab295642ac65588ab095602abe5578aae955c2ab65568aac95582aae5558aaa95542aa65548aa89550 else 0x2b9e5738ae695cc2b965728ae495c82b8e5718ae295c42b865708ae095c02b7e56f8ade95bc2b7656e8adc95b82b6e56d8ada95b42b6656c8ad895b02b5e56b8ad695ac2b5656a8ad495a82b4e5698ad295a42b465688ad095a02b3e5678ace959c2b365668acc95982b2e5658aca95942b265648ac89590)) else (if page < 9 then 0x2c1e5838b06960c2c165828b0496082c0e5818b0296042c065808b0096002bfe57f8afe95fc2bf657e8afc95f82bee57d8afa95f42be657c8af895f02bde57b8af695ec2bd657a8af495e82bce5798af295e42bc65788af095e02bbe5778aee95dc2bb65768aec95d82bae5758aea95d42ba65748ae895d0 else (if page < 10 then 0x2ca0593cb27164d2c98592cb2516492c90591cb2316452c88590cb2116412c8058fcb1f163d2c7858ecb1d16392c7058dcb1b16342c6658c8b1896302c5e58b8b16962c2c5658a8b1496282c4e5898b1296242c465888b1096202c3e5878b0e961c2c365868b0c96182c2e5858b0a96142c265848b089610 else 0x2d205a3cb47168d2d185a2cb4516892d105a1cb4316852d085a0cb4116812d0059fcb3f167d2cf859ecb3d16792cf059dcb3b16752ce859ccb3916712ce059bcb37166d2cd859acb3516692cd0599cb3316652cc8598cb3116612cc0597cb2f165d2cb8596cb2d16592cb0595cb2b16552ca8594cb291651)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2da25b40b6796ce2d9a5b30b6596ca2d925b1cb6316c52d885b0cb6116c12d805afcb5f16bd2d785aecb5d16b92d705adcb5b16b52d685accb5916b12d605abcb5716ad2d585aacb5516a92d505a9cb5316a52d485a8cb5116a12d405a7cb4f169d2d385a6cb4d16992d305a5cb4b16952d285a4cb491691 else 0x2e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f22de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d2) else (if page < 14 then 0x2ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b9997322e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b899712 else (if page < 15 then 0x2f225e40bc7978e2f1a5e30bc5978a2f125e20bc397862f0a5e10bc197822f025e00bbf977e2efa5df0bbd977a2ef25de0bbb97762eea5dd0bb997722ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba99752 else 0x2fa25f40be797ce2f9a5f30be597ca2f925f20be397c62f8a5f10be197c22f825f00bdf97be2f7a5ef0bdd97ba2f725ee0bdb97b62f6a5ed0bd997b22f625ec0bd797ae2f5a5eb0bd597aa2f525ea0bd397a62f4a5e90bd197a22f425e80bcf979e2f3a5e70bcd979a2f325e60bcb97962f2a5e50bc99792))) else (if page < 19 then (if page < 17 then 0x30226040c07980e301a6030c05980a30126020c039806300a6010c01980230026000bff97fe2ffa5ff0bfd97fa2ff25fe0bfb97f62fea5fd0bf997f22fe25fc0bf797ee2fda5fb0bf597ea2fd25fa0bf397e62fca5f90bf197e22fc25f80bef97de2fba5f70bed97da2fb25f60beb97d62faa5f50be997d2 else (if page < 18 then 0x30a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836306a60d0c199832306260c0c17982e305a60b0c15982a305260a0c139826304a6090c11982230426080c0f981e303a6070c0d981a30326060c0b9816302a6050c099812 else 0x31246244c48188f311c6234c46188b31146224c441887310c6214c42188331046204c40187f30fc61f4c3e187b30f261e0c3b987630ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c299852)) else (if page < 20 then 0x31a46344c6818cf319c6334c6618cb31946324c6418c7318c6314c6218c331846304c6018bf317c62f4c5e18bb317462e4c5c18b7316c62d4c5a18b3316462c4c5818af315c62b4c5618ab315462a4c5418a7314c6294c5218a331446284c50189f313c6274c4e189b31346264c4c1897312c6254c4a1893 else (if page < 21 then 0x32246444c88190f321c6434c86190b32146424c841907320c6414c82190332046404c8018ff31fc63f4c7e18fb31f463e4c7c18f731ec63d4c7a18f331e463c4c7818ef31dc63b4c7618eb31d463a4c7418e731cc6394c7218e331c46384c7018df31bc6374c6e18db31b46364c6c18d731ac6354c6a18d3 else 0x32a66548ca89950329e6538ca6994c32966528ca49948328e6518ca2994432866504ca0193f327c64f4c9e193b327464e4c9c1937326c64d4c9a1933326464c4c98192f325c64b4c96192b325464a4c941927324c6494c92192332446484c90191f323c6474c8e191b32346464c8c1917322c6454c8a1913))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x33266648cc89990331e6638cc6998c33166628cc49988330e6618cc2998433066608cc0998032fe65f8cbe997c32f665e8cbc997832ee65d8cba997432e665c8cb8997032de65b8cb6996c32d665a8cb4996832ce6598cb2996432c66588cb0996032be6578cae995c32b66568cac995832ae6558caa9954 else 0x33a8674cce919d133a0673cce719cd3398672cce519c93390671cce319c53388670cce119c1338066fccdf19bd337866eccdd19b9337066dccdb19b5336866cccd919b1336066bccd719ad335866accd519a93350669ccd319a53348668ccd119a13340667cccf199d3338666cccd19993330665cccb1994) else (if page < 25 then 0x342a6850d099a1234226840d079a0e341a6830d059a0a34126820d039a06340a6810d019a0234026800cff99fe33fa67f0cfd99fa33f267e0cfb99f633ea67d0cf999f233e267c0cf799ee33da67b0cf599ea33d267a0cf319e533c8678ccf119e133c0677ccef19dd33b8676cced19d933b0675cceb19d5 else (if page < 26 then 0x34ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866904d201a3e347a68f0d1d9a3a347268e0d1b9a36346a68d0d199a32346268c0d179a2e345a68b0d159a2a345268a0d139a26344a6890d119a2234426880d0f9a1e343a6870d0d9a1a34326860d0b9a16 else 0x35306a5cd4b1a9535286a4cd491a9135206a3cd471a8d35186a2cd451a8935106a1cd431a8535086a0cd411a81350069fcd3f1a7d34f869ecd3d1a7934f069dcd3b1a7534e869ccd391a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a58))) else (if page < 30 then (if page < 28 then 0x35b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806afcd5f1abd35786aecd5d1ab935706adcd5b1ab535686accd591ab135606abcd571aad35586aacd551aa935506a9cd531aa535486a8cd511aa135406a7cd4f1a9d35386a6cd4d1a99 else (if page < 29 then 0x36366c68d8c1b17362c6c54d8a1b1336246c44d881b0f361c6c34d861b0b36146c24d839b06360a6c10d819b0236026c00d7f9afe35fa6bf0d7d9afa35f26be0d7b9af635ea6bd0d799af235e26bc0d779aee35da6bb0d759aea35d26ba0d739ae635ca6b90d719ae235c26b80d6f1add35b86b6cd6d1ad9 else 0x36b66d68dac9b5836ae6d58daa9b5436a66d48da89b50369e6d38da69b4c36966d28da49b48368e6d18da29b4436866d08da09b40367e6cf8d9e9b3c36766ce8d9c9b38366e6cd8d9a9b3436666cc8d989b30365e6cb8d969b2c36566ca8d949b28364e6c98d929b2436466c88d909b20363e6c78d8e9b1c)) else (if page < 31 then 0x37406e7cdcf1b9d37386e6cdcd1b9937306e5cdcb1b9537286e4cdc91b9137206e3cdc71b8c37166e28dc49b88370c6e14dc21b8337026e00dbf9b7e36fa6decdbd1b7936f06ddcdbb1b7536e86dccdb91b7136e06dbcdb71b6d36d86dacdb51b6936ce6d98db29b6436c66d88db09b6036be6d78dae9b5c else (if page < 32 then 0x37c06f7cdef1bdd37b86f6cded1bd937b06f5cdeb1bd537a86f4cde91bd137a06f3cde71bcd37986f2cde51bc937906f1cde31bc537886f0cde11bc137806efcddf1bbd37786eecddd1bb937706edcddb1bb537686eccdd91bb137606ebcdd71bad37586eacdd51ba937506e9cdd31ba537486e8cdd11ba1 else 0x3840707ce0f1c1d3838706ce0d1c193830705ce0b1c153828704ce091c113820703ce071c0d3818702ce051c093810701ce031c053808700ce011c0138006ffcdff1bfd37f86fecdfd1bf937f06fdcdfb1bf537e86fccdf91bf137e06fbcdf71bed37d86facdf51be937d06f9cdf31be537c86f8cdf11be1)))) else (if page < 39 then (if page < 36 then (if page < 34 then 0x38c4717ce2f1c5d38b8716ce2d1c5938b0715ce2b1c5538a8714ce291c5138a0713ce271c4d3898712ce251c493890711ce231c453888710ce211c41388070fce1f1c3d387870ece1d1c39387070dce1b1c35386870cce191c31386070bce171c2d385870ace151c293850709ce131c253848708ce111c21 else (if page < 35 then 0x395672a8e549ca8394e7294e521ca339447284e501c9f393c7274e4e1c9b39347264e4c1c97392c7250e499c9239227240e479c8d39187228e449c88390e7218e421c8339047204e401c7f38fc71f4e3e1c7b38f471e0e3b9c7638ea71d0e399c7238e271c0e371c6c38d671a8e349c6838ce7198e329c64 else 0x39de73b8e761ceb39d473a4e741ce739cc7394e721ce339c47384e701cdf39bc7374e6e1cdb39b47364e6c1cd739ac7354e6a1cd339a47344e681ccf399c7330e659cca3992731ce631cc53988730ce609cc0397e72f8e5e9cbc397672e8e5c9cb8396e72d8e5a9cb4396672c8e589cb0395e72b8e569cac)) else (if page < 37 then 0x3a7474e4e9b9d363a6a74d0e999d323a6274c0e979d2e3a5a74b0e959d2a3a5274a0e939d263a4a7490e919d213a40747ce8f1d1d3a38746ce8d1d193a30745ce8b1d153a287448e889d103a1e7430e859d0a3a12741ce831d053a047404e801cff39fc73f4e7e1cfa39f073dce7b1cf539e873cce791cf0 else (if page < 38 then 0x3afc75f4ebe1d7b3af475e4ebc1d763aea75d0eb99d723ae275c0eb79d6e3ada75b0eb51d693ad0759ceb31d653ac8758ceb11d613ac0757ceae9d5c3ab67568eac9d583aae7558eaa9d543aa67548ea89d503a9e7538ea69d4c3a967528ea49d483a8e7518ea29d443a867508ea09d403a7e74f8e9e9d3c else 0x3b947724ee41dc53b88770cee11dc13b8076fcedf1dbd3b7876ecedd1db93b7076dcedb1db43b6676c8ed79dae3b5a76b0ed59daa3b5276a0ed39da63b4a7690ed09da03b3c7674ecd9d9a3b327660ecb9d963b2a7650ec89d903b1e7638ec69d8c3b167628ec49d883b0e7618ec29d843b067608ec09d7f))) else (if page < 42 then (if page < 40 then 0x3c1e7838f069e0c3c167828f049e073c0c7814f021e033c047804f001dff3bfc77f4efe1dfb3bf477e4efc1df73bec77d4efa1df33be477c4ef81def3bdc77b4ef61deb3bd477a4ef41de73bcc7790ef19de23bc0777ceef1ddd3bb67768eec9dd83bae7758eea9dd43ba67748ee89dd03b9e7734ee61dcb else (if page < 41 then 0x3cb0795cf2b1e553ca8794cf291e4f3c9c7934f261e4b3c947924f241e473c8c7914f221e433c827900f1f9e3e3c7a78f0f1d9e3a3c7278e0f1b9e363c6a78d0f199e323c6278c0f179e2e3c5a78b0f159e2a3c5278a0f139e263c487888f0f9e1e3c3a7870f0d1e193c30785cf0b1e153c28784cf091e10 else 0x47ca91f1351a6a04294857905da497441c96bd2aca547415a87590a9a24e4bd698b5074a0b94b3a9c8cffc26eb4e608ef537726ec3e5e9cf4f6d1ea13d047a04f401e7e3cfa79f0f3d9e7a3cf279e0f3b9e763cea79d0f379e6d3cd879acf351e683cce7998f329e643cc67988f309e603cbc7974f2d9e5a)) else (if page < 43 then 0x41ae98dd38d25f94e02976d33a25e149a07ea52959f35487695d10a9242e4b3483cd12e1f2b4aec994138b241d437e977129b26dd43729a652a3270642f29c1d260a4343fa697ed0dea1c04d8a8b40f8926113f6e8ac4fdd254547d49964f9f270c4e7e9c71019a6d444d69b2937b25aa496a86010de2010 else (if page < 44 then 0x47e69a71371a0534b56886138f20d13f807c30f85a22c3f26885d10324ca45a692752f824fd43e8873913ba68047f48ff12bca6b1415292012ca26dc43ca903127b9fb54c4681d4f8ba187406895c1104a6624d0e9308f9a26a94cb67ee10a325cb410c92912c4a724497087e9076a42c4a388585325a58f else 0x221947fc8f6500723e03fb88f91272a40444387dd913323de49e289d120f24093e827ead34b2200))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7913 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-7913)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 64, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg44 : ∀ i : Fin 21, wantedMask (2816+i.val)=outRhs (2816+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2837) : wantedMask i=outRhs i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2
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
