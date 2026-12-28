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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x420104040c102034c0d203440d0033c0ce03340c903200c7030c09502500930248091024008a0224088021c086020407401c407001bc06e01b406c01ac0680190063017c05e0174059015c0560154053013c04b0128049012003000bc02e00b402b0094024006c01a00640180058014 else 0x7fc1fe07f41fc07ec1fa07e41f807dc1f507cc1f107b41e107801c907201c707181c307041bf06f41b006a01a506901a3068419f0660195064418e062c188061418005f016d05b016b05a4161058015f057815a055c13104c012f04b812d04b012b049c126048410d043010b0428109) else (if page < 3 then 0xab82ad0ab02ab0aa82a90a982a50a902a20a842a00a7c29e0a7429a0a602960a502930a1c28009e827709c026f09b826c09a826909a026709902630988261097425b096825909602570958253094024e08f423a08e423808d423408c823108c020e083420b0824207080c2020804200 else 0xdb036b0da83690da03670d983650d883610d7c35e0d4434f0d3433f0cf833d0cbc3290c9c3260c943240c583150c503130c183050c103030c083010c002fc0bec2fa0be42e90b842df0b782d80b5c2d60b4c2d10b402cd0b302cb0b282c90b1c2c60b102bf0af02b60ac82b10ac02af)) else (if page < 6 then (if page < 5 then 0x112043b10e843910e043710d443410cc43210b442c10ac41e107041b105840c102c40a10244080ff03fb0fe83f90fe03f70fd83f20fc43f00f703da0f643d80f5c3d60f4c3d20f403cf0f243c50f103c30f083c10ef83bd0ef03bb0ee43b80edc3b60e7839d0e703990e503750db836d else 0x13e44ee13b04eb13a84e913a04e713984e413884d8132c4c913204c313004bd12ec4b912e04b712d84b512d04b212c04af12b04ab12984a212844a01268493123c48e123448b1228489120c47e11f447c11ec47a11e447811d847511d04721190458115c451113c44e113444c112c449) else (if page < 7 then 0x16c45ac16ac5aa16a45a8165859016345891618585160457f15e457815d856d15b056b15a854d151854014fc53e14f453c14ec53a14e453814dc5231488521148051f147851d147051a1464518145c5161454514144c5121444510143c50e143450c142c50a1424508141c5051410503 else 0x19c466b19a86691998665198c660197c65e197465c196c65a1964658195c656194c652192c64a1924648190863518c062d18a4628189c625186861918606171858615184860d182060218005fd17e85f917c85ed17a85e917a05e517905de17645d117285c817085c117005bb16d45b3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1d5474c1d0c73d1cec73a1ce07311ca87291c9c7261c947241c8071f1c7871d1c7071b1c687191c607171c547141c4c7111c3870c1c2c70a1c247081c1c7051c086fc1be06ef1ba06e61b906dd1b606cc1b186c21af86bb1ae46b71acc6b11aac6aa1aa06951a3868b1a2468319f0674 else 0x1ff07fb1fe87f91fe07f71fd07f31fc87f11fb87ed1fac7e31f707db1f647d81f5c7d61f547d41f4c7d21f447d01f387cc1f2c7ca1f147bd1ef07bb1ee87b91ee07b21eb07961e547941e3c78e1e3478c1e2c78a1e247881e187841e087781dd47741dcc76f1da075f1d7475c1d68758) else (if page < 11 then 0x237c8dd23688d923608d723588d523508d323488ce23348cb22ec8ba22e48b622ac8aa226489622508932244890223c88e223488c222c88a2224887220c87221bc86221848602154850213c84620d082b209c824208c8222084820207c81e206c8192060817204880e203480720007fd else 0x2650993264498925f497c25dc97625cc97225c497025bc96e25b496c25ac96a25989632588961258095e257495c256c95a2564958255c9562554954254094d24f493c24e092e247891d247091a2464918245c9162454914244c91224008fa23c48f023bc8ed23b08eb23a88e923a08e4)) else (if page < 14 then (if page < 13 then 0x2918a452910a432908a412900a3f28f8a3d28f0a3b28e8a3928e0a3728d8a3528c4a2c28aca2a28a4a28289ca0f2828a072818a0527e89f927b49e9279c9e627909e327889e127809df27789dd27709db27649d427489ce27349c326e49b226c09aa26a49a5267899c26609972658995 else 0x2ac0aae2ab0aaa2aa0aa62a90aa22a80a9e2a70a9a2a60a962a50a922a40a8f2a38a8d2a30a8b2a28a872a18a852a10a8029fca7e29f0a7929e0a7729d8a7529d0a7329c8a7129c0a6f29b0a6b29a8a6929a0a672998a632988a602974a5c296ca5a2944a4d2930a4b2928a492920a47) else (if page < 15 then 0x2f68bd22f40bcc2f28bc82f18bc42f08bc02eecbb72ed8bb52ed0bb22ec0bae2eb0baa2ea4ba82e98ba42e88ba02e78b9c2e68b962e50b922e40b8e2e30b8a2e20b862e10b802df8b7c2de8b782dd8b742dc8b702db8b662d90b622d84b5f2d60b522d40b4e2d18b422d00ab62ad0ab2 else (if page < 16 then 0x31f0c7831d8c7431c8c7031b0c6a31a0c663190c623180c5e3170c5a3160c563150c523138c4c3128c483118c443108c3e30f0c3830d8c3430c8c3030b8c2b30a4c25308cc21306cc163048c103038c0c3018c043008bfe2ff0bfa2fe0bf62fd0bf22fc0bec2f98be42f88be02f78bdc else 0x4475119445d113444510d443110a441910344050ff43f90f943dd0f543cd0f243b90eb43a50e743990e443890dd436d0d9434d0d1433d0c943210c743150c143010bf42f90bc42e10b742d90b042bd0ad42a90a942990a54280c9e3258c943248c903238c8c3228c883218c823200c7e))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x46d91b546bd1ab46a91a946a11a746951a3468119d466d199465d196463d18d462d189462118145fd17d45f117b45e517545c917045b916c45ad1644589160457915c45551534549151454114f453514945211474515143450513b44e513744d913444cd13144b512c44a9126449111f else 0x4995264498d26149612574955253494925149412464911243490924148ed23a48e52384895223488521f48592134849211484120f4821202480520047fd1fe47f11f647c91f047bd1ee47b11e847911e347851df47751d847551d347451cf47251c747151c346f11bb46e91b946e11b7) else (if page < 20 then 0x4c893204c7d31e4c753184c593144c4930b4c293094c213074c193044bfd2fd4bed2fa4be52f84bd92ef4ba92e84b9d2e64b952dd4b592d44b492c64b152c44b0d2c14ae52b64ad12b34ac92a74a912a34a8929a4a652984a5d2964a5528d4a252874a1528349e127649d1272499d266 else 0x4ed93b14eb13ab4ea13a44e8939d4e7139a4e5d3934e4538d4e293894e213824dfd37e4df537b4ddd3744dcd3724dc536f4da93674d993654d913634d8935c4d613564d553544d4d3524d3934b4d213464d153444d0d33f4ced33a4ce53374cd13324cc132e4cb132b4ca93294c9d325)) else (if page < 23 then (if page < 22 then 0x5251493524148d522d48a5225488521d4855211483520548051fd47e51e147751d947551d147351c547051bd455514d451514144e513544c512d44a5125448510943f50b942d50ad42850914235089421508141e50714175059415504140d502d4065015404500d3f44fc93f04fb53ba else 0x54395055411503540950153f14fb53e94f953e14f753d94f453c94f153c14ef53b94e953994e453654d853354ca531d4c653154c453054be52f54bc52ed4ba52e54b852dd4b652d54b452c54b052bd4ae52b54ac52a94a952994a4528d4a252854a0527d49d526d49a52654975259495) else (if page < 24 then 0x573d5ce57315cb57295c957115ab5681596565559355e55765595564558d56255815565545550553d54e552d54a5519544550d54054f953d54f153954dd53654d553354c953154c152f54b552c54ad52a54a5528549d5265495524548d520547951d546d51a54655185459514544950f else 0x5c157035c016ff5bf56fc5bed6f55bc96ee5bb56e95b956e45b816d45b496d15b296c65b116be5aed6ba5ae56b65acd6a95aa16a45a896a15a8169f5a556915a3d67c59c567059a1666598565a5965654591564358f963a58cd62c58a9624588960f58155fc57d55f057bd5db57695d3))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x5ff97fd5fe17f75fd97f55fcd7f25fb97e85f957e25f857de5f657d75f517d35f497cd5f317cb5f257c75f117c15efd7b65ec57ad5ea57a75e7d79a5e5d7905e3d78c5e257885e0d7825e057805df177a5de57785ddd7755dd17695d857605d757565d4574f5d0573d5ccd7135c4170b else 0x63658d863598d4634d8d263418ce631d8c5630d8c162dd8ae62998a4628d8a1627589c626d899622d888621588361fd87c61e587861d187161c186f61b986c61ad8696199864618d862616184e613584c612d843610183f60d183260bd82c60a982860998206075817603d80d60297ff) else (if page < 28 then 0x67d59f467cd9f067a59e8679d9d567419ce67319c867199b566c59af669d9a666959a16625988661998565f597565bd969654d94c652d94864f593c64ed93864dd93364ad9296491922647991a6455913643590c642d90a6419904640990164018fc63ed8f963c18eb63958e063718db else 0x6be5af86b99ae06b55ad16b19ac56afdabd6abdaae6aadaaa6a99aa46a61a8b6a11a7a69b9a68699da626985a606975a576959a536949a486919a456909a3d68eda3868dda3468cda3168c1a2f6899a236885a1d6871a14684da126841a0e6829a086819a04680da0268019fe67f19f8)) else (if page < 31 then (if page < 30 then 0x7029c097019c04700dc016ff5bfb6fe9bf36fc9bf16fc1beb6f29bab6ea1b9e6e69b966e51b936e49b906e39b8d6e21b876e09b816df9b7b6dc1b6d6dadb6a6d91b636d85b606d69b586d59b536d3db4d6d31b4a6d19b416d01b3f6cf9b376c89b216c65b0d6c25b086c1db026bf1afb else 0x723dc8e7231c8b7229c887219c857211c837209c8071f9c7c71e9c7971e1c7771d9c7571cdc7271c1c6f71b9c6d71b1c6b71a9c667195c62717dc5e7175c5c716dc5a7165c577159c557131c4b7129c4870f5c3c70e9c3970d9c3370c9c3070b9c2970a1c267095c207079c1b705dc10) else (if page < 32 then 0x748dd1e7475d1c746dd1a7461d167451d137449d117439d0c742dd097421d067401cff73f5cf573cdcf173b5ceb73a9ce57389cdf735dcd57339ccb7321cc6730dcc272fdcbd72e9cb472cdcb172bdcad7299ca57291ca37289ca17281c9f7275c9c7269c997261c967255c927245c90 else (if page < 33 then 0x7641d8e7631d897621d867615d837609d817601d7f75f9d7d75f1d7475c1d6e75b5d6c75add6a75a5d687599d647589d61757dd5d756dd597561d577551d50753dd4e7535d4c752dd497521d467515d44750dd417501d3f74f9d3c74edd3874ddd3674d1d3274c5d2c74a1d277499d25 else 0x797ddf777d9df477cddf077bddee77b5deb77a9de8779dde67795de37781dde776ddd97761dd77759dd57751dd37749dd1773ddcd7731dc97721dc77719dc4770ddc17701dbf76e9db976e1db176c1dae76b5da8769dda27685da07679d9d7671d9b7665d987659d957651d91))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def rhs (i : Nat) : Nat :=
  let r := refAt i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r) else prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet) (r-5054))

noncomputable def seedValue (i : Nat) : Nat := rhs (if i<2174 then i else 0)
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
theorem inPg0 : ∀ i : Fin 64, refAt (0+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg1 : ∀ i : Fin 64, refAt (64+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg2 : ∀ i : Fin 64, refAt (128+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg3 : ∀ i : Fin 64, refAt (192+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg4 : ∀ i : Fin 64, refAt (256+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg5 : ∀ i : Fin 64, refAt (320+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg6 : ∀ i : Fin 64, refAt (384+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg7 : ∀ i : Fin 64, refAt (448+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg8 : ∀ i : Fin 64, refAt (512+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg9 : ∀ i : Fin 64, refAt (576+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg10 : ∀ i : Fin 64, refAt (640+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg11 : ∀ i : Fin 64, refAt (704+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg12 : ∀ i : Fin 64, refAt (768+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg13 : ∀ i : Fin 64, refAt (832+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg14 : ∀ i : Fin 64, refAt (896+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg15 : ∀ i : Fin 64, refAt (960+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inPg33 : ∀ i : Fin 62, refAt (2112+i.val)<7776 := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem inEq (i : Nat) (hi : i<2174) : refAt i<7776 := by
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
theorem seedOk (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2722, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet) j))) (i : Nat) (iok : i<2174) : Sat f (rhs i) := by
  have e := inEq i iok
  unfold rhs
  split
  · exact hr _ (by assumption)
  · exact hi _ (by omega)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem seedInit (f : Nat → Bool) (hr : ∀ j < 5054, Sat f (rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) j))) (hi : ∀ j < 2722, Sat f (prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet) j))) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  split
  · exact seedOk f hr hi _ (by assumption)
  · exact seedOk f hr hi 0 (by decide)

def p0 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 195556533273436661 195701595935807466 305480045186846686 206956295600802658) (.w4 203725097269665710 267023536143667254 144048485204820638 67768667850999782)) (.seq (.w4 60590128252652442 139971186794237706 42157872152125410 190066744725144642) (.w4 192323586957972758 59183431779292514 203726222633272974 122234131617878070))) (.seq (.seq (.w4 123359417358814518 300412958633559614 238735305292976094 27380684976226806) (.w4 137995042445266698 118438342558686074 258605442009337230 7811250607956454)) (.seq (.w4 95077512790605950 189649570384125946 59041182493771670 204849674498936210) (.w4 304916936221333482 204144088580953666 59746192975012334 118720779666654878)))) (.seq (.seq (.seq (.w4 189366746800397206 306078187964531514 8094473673449957 120686530171176634) (.w4 303508148411762514 38078254724747146 53270309760342386 190353257828385482)) (.seq (.w4 68333928438371602 122236824440997522 204286282072001846 215404981738477242) (.w4 118717850442210198 98595318923597470 300413495606054878 305894646894633434))) (.seq (.seq (.w4 291263779765330426 135467119010447886 260582814887644454 10486384128360734) (.w4 303500400084844766 192740877265740282 189790290692740378 206956278420408214)) (.seq (.w4 189366746800398254 204849674326838574 305617685946764018 306078188196143450) (.w4 115625121778306209 270569623157017782 59322666055307270 300410137017259770))))) (.seq (.seq (.seq (.seq (.w4 146021361365224750 89442944404133126 123217245288074398 192747538756731362) (.w4 204144131463255314 5814684606072422 16962700885696382 89440742004033514)) (.seq (.w4 139972187516634962 27374238327709758 38078254763543910 2746006703768750) (.w4 114492032163059034 118997276638512786 270577126501586618 59322666055307270))) (.seq (.seq (.w4 288021028988065206 200487001340584382 204847776041080250 204145986951780014) (.w4 58901475974128110 248481358200768134 206956295600802658 118717850442208926)) (.seq (.w4 258579286950879150 211426244764054 122236313461924342 306042995140272474) (.w4 113648934328771063 270577156587062050 200487001340579846 142924887464155114)))) (.seq (.seq (.seq (.w4 303790765924357802 59041182505443818 92958930032986978 59464533084931722) (.w4 118720779666654870 146021361365229914 195141445315040518 125300872593084322)) (.seq (.w4 136591872107681726 10066344913608186 122377287276366598 195557585577380474) (.w4 190072637502726574 59182989421647134 59322666055304846 146021361399568122))) (.seq (.seq (.w4 121535988913083654 127411939122550562 81142036191052446 120409689592499430) (.w4 30892817256743674 247772774229940370 217798115985919766 192746164506793602)) (.seq (.w4 113510576298595594 58619657183495826 203726222633272958 300407791875723318) (.seq (.w4 291123531829715418 165864165899964178 167412312762421854 169101235671470758) (.w4 164316234046444246 163049635304510222 160938620222247738 159390559388242782))))))) (.seq (.seq (.seq (.seq (.seq (.w4 157701739591308166 156012949859144630 154324142946849766 152776099292714006) (.w4 151368728702948434 150099488556259246 149679015620447042 60589539646048102)) (.seq (.w4 166850818735544842 201190388008424354 218355375056031134 38500918186417658) (.w4 73983130534850 42010447536390154 300551428463592626 93241616308576226))) (.seq (.seq (.w4 229759990808645014 189931041068356794 148834448927954206 146723322136170614) (.w4 146161664966725698 154887393540380294 97463822474089746 59041182486563442)) (.seq (.w4 96477332881083246 285351573445084826 118717850442208926 174729300608224658) (.w4 204987920802584354 98592973777212446 180079485605581650 94369753897178554)))) (.seq (.seq (.seq (.w4 29071618057511258 152877131023327722 155167730357440778 156995256123461854) (.w4 158545623354773906 162345604262072754 165301198895125022 167271613929034374)) (.seq (.w4 166286485904364198 164316195391738566 163049613829673714 160797856964219674) (.w4 159249783245050694 157560980627985266 155872238140463658 154042702329746422))) (.seq (.seq (.w4 152776125062517814 151368801717392490 149961486962070690 148976354607174850) (.w4 210055230588392590 165863642065344342 193871815314311790 60590677830733918)) (.seq (.w4 135890907721176302 140250303988565426 42157872152125410 2745147724203074) (.seq (.w4 146723322178114846 146020927478370370 147006085654581306 174729223364613790) (.w4 181200403347478306 195560050990978734 190634900297028954 202597651254678314)))))) (.seq (.seq (.seq (.seq (.w4 190353640051644462 17669840307457458 138282083596048986 253824168594840442) (.w4 71146526358045042 258605441971848050 7811250607956106 190071894341517438)) (.seq (.w4 154887393580619018 59182985134019858 58478215341606542 146021361399568122) (.w4 121530551484486918 217800430925449970 305480045028251886 271244071507141082))) (.seq (.seq (.w4 75507447116143486 208508934867584658 54958176281074559 226094875983937830) (.w4 120121832239602566 104500452190264190 27096113428104890 189508828660171530)) (.seq (.w4 59182985215677726 203726222633272974 195699100539359286 224555830366505714) (.w4 304917091032957890 71285446127616826 126037986463254222 94368151714071010)))) (.seq (.seq (.seq (.w4 134616118547618635 224126926321813258 27095640979476314 247347074347238154) (.w4 253824486441557882 202316326614014190 63126555470267330 58619657183495826)) (.seq (.w4 203726222633272958 300407791875723318 304917090775409134 239044301163365315) (.w4 86766832807254670 116469413659741542 190353257828387458 203726222633276690))) (.seq (.seq (.w4 207943262026272822 217835615301606246 192740533822096237 25263127766996242) (.w4 42295882415538186 103943407841250446 231309082418419206 59183577921819934)) (.seq (.w4 146021361326556814 207945997854643462 238733179227675494 4715648822346254) (.seq (.w4 118430598598951798 24567301202576082 297176052262178694 236374635577939502) (.w4 192746843048970694 189790290692871454 92818175364238490 236410111868733058))))))))
def a0 : List (Nat × Nat) := [(2170,62266763971488231679320083),(2171,4198850024461452607190608277397523),(1377,19961596280710236732390649139133898747877153067005336807449679300426719251),(1759,35352758416725667433653689438273492243537634361388),(1746,66466328971915068154561750449659453459),(240,4158369385480933713016630360137747),(1547,189339092270112961852402450058518389929859783447437320),(1595,31904068327063762536565529552041017363),(1679,1160645819286954028482886413970297096374044314682077626253107498572926231461331093944783620442820604902760467)]
noncomputable def s1 := ReplayFast.carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s0,ReplayFast.get4 s0 0) p0).1 a0 = true := by
  simp only [s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : ReplayFast.Good4 f s0) : ReplayFast.Good4 f s1 := ReplayFast.splice4 h ok0

def p1 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146021361399568957 207943347859821830 56937481739377510 204847793223176166) (.w4 305617716055971502 33856671280595770 201049556065491519 63404684563652830)) (.seq (.w4 23574214465228646 221313967517404510 189790385019093726 137856052864944402) (.w4 71285374008721843 125471643517781710 221348550582665698 118291695066222061))) (.seq (.seq (.w4 127158491894056834 283665060020421278 143341598019885202 289998736722431206) (.w4 143202131935956326 58621542711105582 59182199118825086 203726222633272974)) (.seq (.w4 300407791875723318 190635188085787958 305617707479144110 246792491162207034) (.w4 41728915682067394 290279842426324154 16399746484083098 59183431774437878)))) (.seq (.seq (.seq (.w4 146021361326556814 290312600029697286 287181925356209209 212388329882690) (.w4 30892830058414082 285351135482290234 304911400196443538 56228391327569606)) (.seq (.w4 230319071022194747 258605154293973226 122380018875565242 190073037016864190) (.w4 206956261240018206 189366746800398254 121535988916358446 204849674409678626))) (.seq (.seq (.w4 125439501197844974 136734211631417006 75509328465169358 59041182468344850) (.w4 189366746800396026 230598539222813998 118439424883628674 8233450429422222)) (.seq (.w4 10344336393175226 70375187087378 31174309330355078 290275199613993838) (.seq (.w4 63126551172945178 118995348198329362 204849661522152830 207805548070904302) (.w4 300407057480095210 92817406793941818 285351573444298370 118717850442208926)))))) (.seq (.seq (.seq (.seq (.w4 229868362584626966 223247266560411310 6517938314479790 10070832883238218) (.w4 125476299301388382 135323362373732562 207807759952184038 190068866609518058)) (.seq (.w4 59183431785977118 58478215351961230 146021361399568122 207948806763255046) (.w4 304917090775409134 135291125355709378 192747538916776082 59041182457599250))) (.seq (.seq (.w4 146021361399568122 304916936240076038 225116443894651767 13159331081947142) (.w4 70375262061890 42156935998537738 287462661524358314 92818866975610122)) (.seq (.w4 203723830198208130 205128512259166262 13198346644690606 63406471419858461) (.w4 201052536654727398 30754815562421838 137856637100171130 27374268290633478)))) (.seq (.seq (.seq (.w4 236372982052359526 305612489106064958 59041182457594682 206956261240015122) (.w4 189366746800398254 207948944371420462 28784983592247786 285354515727065490)) (.seq (.w4 222125588726091134 118719130392928710 204990399013527470 302523122431792566) (.w4 190212516145471882 222163413370706495 59183607996028406 59604149627586190))) (.seq (.seq (.w4 189366746800396026 304385975286697262 302234634832777017 300554125750242054) (.w4 200202811941131770 59041182486569418 206956287010605750 189366746800398254)) (.seq (.w4 121535988916358446 283556822714619682 10345419004124341 304210907974402050) (.seq (.w4 122377364490099530 63126568352684606 59746192745498258 203726222633272990) (.w4 122234131617878070 217797626337108314 136277726649456058 93104860280201618))))))) (.seq (.seq (.seq (.seq (.seq (.w4 97466588533033734 285351573444822674 118717850442208926 300407177701299990) (.w4 304247917690028850 247912128821791901 200205255684593834 120824012357179822)) (.seq (.w4 59183607991443322 203726222633272974 300407791875723318 258578603969025826) (.w4 70684461310358 135325849098061114 304487315076219658 200627416608481746))) (.seq (.seq (.w4 236372346353555850 108721636224472346 59746192745498258 203726222633272990) (.w4 122234131617878070 208508947810689370 283520053535774766 247382353380188650)) (.seq (.w4 23014786341214433 221313829184834910 224125977290932730 251147806873685994) (.w4 111825231238597790 200627416608478802 302377755945802122 28222039105146758)))) (.seq (.seq (.seq (.w4 247349823040717610 283523201650723602 33854012602128066 108721636224079206) (.w4 81699913784167606 59746192744973954 203726222633272990 300407791875723318)) (.seq (.w4 208508935006659034 252275767208157674 270009035567857758 94226619749835142) (.w4 229756829570631314 197950118585111994 189650609783248310 59322666055308554))) (.seq (.seq (.w4 189366746800396026 29493734971772206 139547866175570202 122377768312709514) (.w4 197954288998353494 140813825138821874 121533179925436646 190212498862711274)) (.seq (.w4 59183088297645326 59322666055304846 146021361399568122 300407899184108806) (.seq (.w4 224969628113543642 86768795607433598 298297283536686438 116467730049993874) (.w4 192744390600100730 97888715091809566 14988643658930907 10344637052813598)))))) (.seq (.seq (.seq (.seq (.w4 240027788537693622 17663501857915770 119838806747447358 189790290692740378) (.w4 190778901907838246 225005775374590442 16114771026051533 136876400818716958)) (.seq (.w4 23580394930905122 71146633756085794 225820015491484922 241859089855221134) (.w4 197953580428888798 195279645480521722 256221834071840562 189508828603288982))) (.seq (.seq (.w4 113510657903105310 59041182500064082 206956287010605750 189366746800398254) (.w4 304916936243350830 121393615109297446 54367236879360490 55666029709034930)) (.seq (.w4 71283561716190006 215547922364566170 302657165120439570 235950730970472750) (.seq (.w4 100560047358943674 58619996485912210 59604149627586174 96477341471279698) (.w4 285351573445084826 118717850442208926 190497495815359890 305474423114372398))))) (.seq (.seq (.seq (.w4 135432030172024246 144187788081039522 144048914691196942 301252268191056534) (.w4 31595873355236202 70383786205150 249888595406292294 125612093188669966)) (.seq (.w4 101404459422910438 197956359171280270 195279645461780854 302662357665781554) (.w4 190071860095556722 192464307266458890 73537139459558226 59464533084669570))) (.seq (.seq (.w4 203726222633272982 122234131617878070 190775478987858266 29071613684947814) (.w4 139647807059199570 72552513982761010 120119989753677246 295203790330859230)) (.seq (.w4 47500601221514542 778224562013386 11056957626843150 283376004438622514) (.seq (.w4 204430438199788806 33856636857683906 29069672361035346 59183388838006198) (.w4 241894381419824782 0 0 0))))))))
def a1 : List (Nat × Nat) := [(2060,2687551529635166522515183141856947389302448147),(564,129363955060835980313600145),(2055,149915693994296223437545645),(93,1397788602463573564132331278642719036247294960085263319059),(1679,2555846082365536679169889847730195),(2162,579423948100786665052131164179),(1592,4861894602768897837041990588346551281975238675),(1547,37388736347852165344996925770272235535),(2170,7084261334829181952019),(1598,2141086618618863851445269187384441906116321297),(1718,3402429710610210062732488110346060255859138431925317001235)]
noncomputable def s2 := ReplayFast.carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s1,ReplayFast.get4 s1 0) p1).1 a1 = true := by
  simp only [s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : ReplayFast.Good4 f s1) : ReplayFast.Good4 f s2 := ReplayFast.splice4 h ok1

def p2 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 285351573615085213 118717850442208926 121393615109297446 97891106362860010) (.w4 144332335287574026 302662318999146490 59183225671195762 59322666055304846)) (.seq (.w4 146021361399568122 246792353549325574 95492561343906755 2182467441233298) (.w4 276304225967604970 44266065485826966 226384709074360010 192322130878858294))) (.seq (.seq (.w4 59041182493775202 146021361399568122 300407899184108806 246789007836646710) (.w4 65062749127511418 125328904545437350 17666431108714206 30899706300793322)) (.seq (.w4 58478215326532362 146021361399568122 304916936240076038 256531007329341258) (.w4 95492561472003133 123219091186879890 106189907551652334 125330459280215850)))) (.seq (.seq (.seq (.w4 58620829918633670 114493380698375806 115621668567058066 246792456650957146) (.w4 59604149627587962 189366746800396026 114390207164779822 63404444044429573)) (.seq (.w4 127019670031110018 23574244432478950 114350147767831902 137719460059482558) (.w4 224268952286468986 71410309464950 10485258841030662 298865293113625814))) (.seq (.seq (.w4 235950730970468314 81699145212829790 102529044880362062 58901475758114466) (.w4 59322666055304838 146021361399568122 304916936240076038 121393615109297446)) (.seq (.w4 31562876291195370 249880349069477194 127298159893742238 115336542930145278) (.seq (.w4 225820015491485114 144332335431879390 208930760925321590 122379065394796314) (.w4 192464307265803622 96477350061476690 285351573445084826 118717850442208926)))))) (.seq (.seq (.seq (.seq (.w4 190497495815359890 305474423114372398 276169763389512410 298998565895602682) (.w4 142640457474704438 118997276762903898 246792456632341798 59604149627587962)) (.seq (.w4 189366746800396026 273911495319817518 71285374078749118 17807117175820034) (.w4 218924587262610774 47499853690504806 2745422588216522 10344211837026306))) (.seq (.seq (.w4 43841104169468210 302664616657486774 141938114529007282 249888681533315634) (.w4 68330354922556834 58619996485912210 59604149627586174 96477341471279698)) (.seq (.w4 285351573445084826 118717850442208926 190775478987858266 241866696078203750) (.w4 103375239494928659 225785081193107270 122237473018678486 228214944981621079)))) (.seq (.seq (.seq (.w4 22729445837674839 27375887594491742 74243176467341474 140535214821674094) (.w4 190353249187073914 249917912889100438 249882445076961553 76181792474336082)) (.seq (.w4 125892185155503834 74247020294906026 140107204156001238 249883849551318894) (.w4 193163484815491642 189790720191829682 61997223881412662 208928536051387574))) (.seq (.seq (.w4 101967628388210486 115622737097755014 228210229106641674 256218947841889786) (.w4 101970089327922478 59464533085193874 228248553079244438 270576280485828897)) (.seq (.w4 115619087342701966 288023627290714414 303790765859475394 59183607904278870) (.seq (.w4 58478215351961230 92958930032986978 59464533084931722 203726222633272982) (.w4 300407791875723318 65944688630930278 145878605141707170 81981470381087679))))))) (.seq (.seq (.seq (.seq (.seq (.w4 126315364259004514 140393639815350334 111538859843587958 203725140355123978) (.w4 208928531818942518 217369983976183606 31456136481544130 74592971195714)) (.seq (.w4 80153682633359370 294214324343866538 111958684247987570 139404770931180518) (.w4 189790385139289926 30579474698016046 17810213665970554 189790385116480266))) (.seq (.seq (.w4 57635766198015322 7392494617593070 30470222444436614 189508824305833222) (.w4 9887739498790958 30477760286889694 351863058138434 35119898226656442)) (.seq (.w4 190212516045067954 122799280595604754 48064487364264803 266346416166215974) (.w4 206675013875597838 125612093289207530 115335301781196682 243412377629558758)))) (.seq (.seq (.seq (.w4 44406931833818210 197950264651220582 208086752594171702 189508910142135410) (.w4 85781859416347922 59183607867050834 59322666055304846 146021361399568122)) (.seq (.w4 300407899184108806 28500202745437030 241859867079672626 305474423061943598) (.w4 293375202714952154 98730855002868818 259209082529714134 125330858765261113))) (.seq (.seq (.w4 139439332359864826 46660771856187673 190212515875456322 73823745985449378) (.w4 142468458012018858 110412234235779190 203723830198208130 296924539038928950)) (.seq (.w4 133918010259873053 240176982933183090 27377567012816946 31604626645519718) (.seq (.w4 47498921647734974 193163579508589902 139406776490853554 200768158391932782) (.w4 192746332006192710 190491023090193682 121393615209960750 204423012220209846)))))) (.seq (.seq (.seq (.seq (.w4 259169439922193382 59183578024321498 206956261240014478 189366746800398254) (.w4 52820804097084718 236228327504681338 119838806815867750 192742165915179158)) (.seq (.w4 66500548633629970 123362230482444634 190492444695397990 59041182469136858) (.w4 146021361399568122 43248528706180358 61717148958657866 277186209391905950))) (.seq (.seq (.w4 53269613965809978 70375187088594 218918599847249222 48349222123799810) (.w4 206250799933097138 291822392789766010 197249566561605422 57633356820190730)) (.seq (.w4 204422273671826866 142782350331285378 303790765859475394 28224830819078006) (.seq (.w4 81701799246496554 75511454445542106 105484639561123990 92818175364238518) (.w4 59746192744973954 58759698918737566 146021361399568122 304916936240076038))))) (.seq (.seq (.seq (.w4 121393615109297446 44825346606735850 141515665674276130 86490589036873466) (.w4 85361107173312930 65937779000016994 9926157117230190 29485699986558846)) (.seq (.w4 63126551172945178 300405970688346502 197953653445698010 59464533224002990) (.w4 10634916810524310 42291626002809242 292250665370719602 59746192803568486))) (.seq (.seq (.w4 146021361326556830 190778373622404358 204426993779024362 76459900308098982) (.w4 135041784116612054 206254454956032486 3449144395368154 123641411952381870)) (.seq (.w4 99435354322967830 356102312893790 302661863663273138 303788107239329174) (.seq (.w4 208086752594171702 192747371476094886 61997975396357394 59746192745498258) (.w4 59322666055304862 146021361399568122 225285382 0))))))))
def a2 : List (Nat × Nat) := [(1608,1188499817858764474575278547089),(314,822024528245728433732353105937),(2014,735089671421867789676631088020891473420400),(1775,601661432471993906507329824857297227464723),(983,2329671614797381913677646756599630732507260950176350863379),(1841,89733193810977905962019493796330971155),(1465,713258095915632007867964302031344309100563),(1718,22107721378889316352695762416691555032777525288979)]
noncomputable def s3 := ReplayFast.carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s2,ReplayFast.get4 s2 0) p2).1 a2 = true := by
  simp only [s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : ReplayFast.Good4 f s2) : ReplayFast.Good4 f s3 := ReplayFast.splice4 h ok2

def p3 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 300407899184110297 121393615109300698 53410642634056170 139689612994741790) (.w4 120685044226788750 116468705039813446 190353257737030522 206956278420409170)) (.seq (.w4 118717850442208926 231134574687227282 135181250292156078 207940203849780714) (.w4 203867088903772587 249317424956382834 70384056731082 300968555558669670))) (.seq (.seq (.w4 189506286018435170 103234411658548578 122375015013746322 142645877748860498) (.w4 92822715274040834 203723830198208130 297311567131906102 121393615044810286)) (.seq (.w4 140675827937124826 305476531938727702 248754247510303079 47076692050910126) (.w4 136586250196951402 276342398503166310 192605126358536150 140674651120279898)))) (.seq (.seq (.seq (.w4 297311678739715366 207804951202565502 92825695909910062 285351573444298370) (.w4 118717850442208926 31284953252435734 26107570770477062 56230435718371698)) (.seq (.w4 258464421034500455 247529610389685130 78186295476555561 271272060709051782) (.w4 74102490467864286 103662340796390266 142497426576314114 71146367450680858))) (.seq (.seq (.w4 105771251417679850 75511536046901890 122232310430501714 122377609402982746) (.w4 58619996543981330 146021361326556798 297593145122034950 190492483493234238)) (.seq (.w4 121533167195070722 105808115201809114 25691616044582445 190353257862333878) (.seq (.w4 294184088860822966 294074742245361894 74571389541294 219630035409896194) (.w4 63126546916116542 206956278420408710 118717850442208926 56228395715731802)))))) (.seq (.seq (.seq (.seq (.w4 247491136126390218 121532918177797630 241863719683825582 248721048515974438) (.w4 47076692015520658 136586250196951402 56227854398327270 199780599471347198)) (.seq (.w4 285351131184960782 241863719683820926 282079157560874278 136589995320606814) (.w4 120685044226787306 299568701212789710 142218120457034438 59041182500064082))) (.seq (.seq (.w4 229760076697767314 208509424530033414 59746192920352546 59322666055304862) (.w4 146021361399568122 142646612166382854 36106451326048022 4574275505163558)) (.seq (.w4 43839738370000194 204568938004415742 190212498862708070 190494064033469710) (.w4 249283452838417710 120682398688939438 71290240428737850 63126546828040618)))) (.seq (.seq (.seq (.w4 121528622988725402 223986700081237430 102534791686068006 59464533085718178) (.w4 203726222633272982 300407791875723318 198095374339608534 207943932148780410)) (.seq (.w4 105808729275046618 51721033436431025 204568938004283782 190353257825375590) (.w4 89196062063924498 79437682383789 219630035409898854 265960406048773414))) (.seq (.seq (.w4 270711206802563325 105764740290251238 113510567664884422 121532643077981842) (.w4 229759763171970974 208508634373491422 121393615156877090 59604149627593194)) (.seq (.w4 206956287010605750 189366746800398254 241198175995366702 240028501549848825) (.seq (.w4 27373508189815662 78606012671397598 289289220998368598 94649205981514758) (.w4 59041182500065226 300409947908937466 200768149729774974 203721137383741826))))))) (.seq (.seq (.seq (.seq (.seq (.w4 56228331237089198 241863719683824326 85188231690523942 73825787091290342) (.w4 137713644567731118 27096229263511298 247488310051799818 231163500229108074)) (.seq (.w4 63126546828040442 300405970688346502 223987481664496090 246789544724338174) (.w4 59604149627587962 206956287010605750 189366746800398254 140674479089978670))) (.seq (.seq (.w4 305476531938727702 135180193900042491 120119959575137770 59041182468343906) (.w4 189366746800396026 89124191087430958 79450436498332538 30891979651223018)) (.seq (.w4 190066302323196190 59041182469133598 241156287151670846 229756125318679934) (.w4 198094850584547230 121393615125681958 96477367241870178 285351573445084826)))) (.seq (.seq (.seq (.w4 118717850442208926 190495571583899898 23434317696836074 96900193964330718) (.w4 261986148241575302 3310296767993686 10351813938056622 192605057639060762)) (.seq (.w4 59183431806421842 203726222633272974 122234131617878070 97885953365577086) (.w4 300410514841078402 137714078615246871 30895553057066342 216946840476255082))) (.seq (.seq (.w4 204568238086496422 352503029106078 192464298631826366 200768149669217922) (.w4 270710571096020558 190773374394501494 224973168169781226 198094850477987606)) (.seq (.w4 246790566926423846 59746192975007098 59322666055304862 146021361399568122) (.seq (.w4 85261038728451334 30752805551545681 31456514625963318 51298825243002178) (.w4 204568938004415394 192464307265803622 123360177554920742 218953702685345342)))))) (.seq (.seq (.seq (.seq (.w4 70800619674525 193028167856096570 71286138496948302 229761309218904314) (.w4 189647388553451006 304916476747257106 140670828428467046 305476531938727702)) (.seq (.w4 46795238545069567 294072345683886702 231167627680357566 297314285753536258) (.w4 293370771334696906 114921120970383534 113506710784248566 59041182505438034))) (.seq (.seq (.w4 102529044880362062 59464533085718178 146021361326556822 121393615042188550) (.w4 99718873687854462 190494536436091870 200627416522459643 94649489439266578)) (.seq (.w4 108617199816216522 10626902570769589 258570619599131930 190066293741003158) (.seq (.w4 231168026070979870 106892864843613798 59183431810615042 58478215351961230) (.w4 189366746800396026 207943996402371886 121668985769792806 135178875349959926))))) (.seq (.seq (.seq (.w4 293369981111179026 114921120970383534 101967774337403638 58619996485912210) (.w4 59604149627586174 206956287010605750 118717850442208926 208365556149196070)) (.seq (.w4 108552772086077206 106087227794459590 106047456280647777 47079432318689454) (.w4 206538562955575298 21884690207413942 192464298683863002 59041182500064082))) (.seq (.seq (.w4 206956261240015438 189366746800398254 304916936243350830 207943931977993594) (.w4 198132521636141786 138417645591006977 133917653848360974 238762250882062622)) (.seq (.w4 302522904188096466 4575190393889166 48202914075837310 223985338373439930) (.seq (.w4 33009037725597706 204571012656464806 190212498862708070 77341123395785998) (.w4 59604149627587766 180980406 0 0))))))))
def a3 : List (Nat × Nat) := [(1718,7600923336360356732947),(1963,1551066595271640429002065234745491847694985040932393959443),(1642,66465963843966687832577900469660557331),(2137,3894537118452429426930056824094739),(1758,38388006922689403593121811),(633,2576118589657799868151870383317011),(1889,25511692509477068666084735238440132678204399674343363761668102),(506,4645167024219234975520417156292627),(1555,17539435915450902750241018925690317448398487420947),(155,1297399245876522565923462438931),(1713,1272640445090814960425479954451),(753,82421872414449409758790923986561204243),(1407,7084261327132600557587),(1380,51361740996961926138509660455664014496002910546826643387497247246339790877515833222864313061400454055529359581218873669454320229317085487123)]
noncomputable def s4 := ReplayFast.carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s3,ReplayFast.get4 s3 0) p3).1 a3 = true := by
  simp only [s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : ReplayFast.Good4 f s3) : ReplayFast.Good4 f s4 := ReplayFast.splice4 h ok3

def p4 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122232319020701073 208365560444163374 28503569899788070 44404436464765714) (.w4 113505645629611206 29066648688466346 58478215351963002 28784984729390098)) (.seq (.w4 241863719683823102 300413474225591590 206956278420408066 189366746800398254) (.w4 81982199561817390 82018265374854302 81982995127671005 135180996891445366))) (.seq (.seq (.w4 233422348084645726 11611317428093826 14145330956535274 70375187087654) (.w4 219622287289025862 57639056146240878 99715746857163974 142782350331285378)) (.seq (.w4 29063169692730146 208506882002718058 246790566926423830 192749312642192678) (.w4 63126641366865166 108722821564008598 58619996485912210 59604149627586174)))) (.seq (.seq (.seq (.w4 206956287010605750 189366746800398254 305515208173751598 130224820481497889) (.w4 116884698257103506 108019980350720030 31036281952996702 131520898732983150)) (.seq (.w4 289429876886543138 108725518874250894 58619408075392658 209350997790492286) (.w4 352803840923442 42432367791768754 193163489110589790 190492178648993174))) (.seq (.seq (.w4 59604149627588242 189366746800396026 292106479175404846 130962471531386214) (.w4 129802530895236718 18507523147635010 23573560622550358 1096498884583810)) (.seq (.w4 242701830892886225 192181002668936646 30752565187249398 56929385676215806) (.seq (.w4 63124730154913186 304916936184497810 31456274098884222 1619771754086582) (.w4 71676601368594 303785603268936874 102531265501269634 203723830199256738)))))) (.seq (.seq (.seq (.seq (.w4 285348880621703222 189790385276917038 241901880459204274 16399703618948713) (.w4 283199525377212894 129834119054295142 113508338721823010 209067340745739090)) (.seq (.w4 208086335984831198 300405979278543542 42291625994166746 130684028738803058) (.w4 59746192812741926 146021361326556830 190778373622404358 204426993779023982))) (.seq (.seq (.w4 234794419490197130 65939475522979898 120683231661067374 56231620980969082) (.w4 90426454228145438 208086335984831926 25264189543877302 193163493405688702)) (.seq (.w4 102531265606782358 192745812186302114 119982705480373522 190492178591318494) (.w4 304917090869911662 59041182457602394 146021361399568122 65058664693044486)))) (.seq (.seq (.seq (.w4 23577392688858890 113227280187330198 120686070627765658 35121117986620718) (.w4 111121350361810514 45951303280823962 59183577803332314 58478215326533262)) (.seq (.w4 97889303520022142 96481898558592506 304916936184759962 42291626017490242) (.w4 130684028738803058 59746192812741926 146021361326556830 190778373622404358))) (.seq (.seq (.w4 204426993779023982 30582601604730506 131062313254191750 120119989696138178) (.w4 119282787840003694 90424770437778782 44825416295450638 86487157414104682)) (.seq (.w4 85359732783778210 111958937643327658 129975050000731766 28922419319604054) (.seq (.w4 14426071670525290 193163493405688702 209215547311459734 130681146895570350) (.w4 130962046330541746 189790290695102574 59041182478698646 102529044880361514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59464533085718178 203726222633272982 304911391503093814 241901880458808978) (.w4 124064058109001881 93949972316227258 130400277437942662 93098619499648954)) (.seq (.w4 197954288906210054 195698486270559410 204706669251466678 207943627113174310) (.w4 190353257874134818 59182985129825634 59322666055304846 146021361399568122))) (.seq (.seq (.w4 304916936240076038 241901880458808978 242280498996249165 45532264735507834) (.w4 30752075367652146 21744318007543082 47359124785004778 217151440355998)) (.seq (.w4 126593381513625614 42433639203933846 71143876292314298 131522956104502478) (.w4 225820015363036530 261986569138675038 209074809823108618 130681108241651118)))) (.seq (.seq (.seq (.w4 130962046330541746 189931041068359790 63126555468043530 102529062060755794) (.w4 59464533085718178 203726222633272982 122234131617878070 130538025790546266)) (.seq (.w4 292145163905339038 290978543453146729 6406959577897674 118439330306392074) (.w4 195560781027941882 59322666055309090 195702489191352954 207943627099541126))) (.seq (.seq (.w4 59041182486564498 146021361399568122 292103700176377094 300413491346214558) (.w4 13441218278362319 129830408283816402 118578427134024706 130396802807963650)) (.seq (.w4 2885597599178234 229753960564198354 98589490407871994 130824229424403898) (.seq (.w4 207942682151032102 241861391952582434 119002868753174142 97466588525437402) (.w4 59182989421643490 59322666055304846 146021361399568122 304952120612164870)))))) (.seq (.seq (.seq (.seq (.w4 288022171278842301 142638288670728683 71713629676440970 101964858038487698) (.w4 285351573444822674 118717850442208926 271521784349401434 116744751118751194)) (.seq (.w4 55944240595244967 73964050696577474 305472099428798210 253967169599510510) (.w4 101966614742898230 59041182500064042 96477341471279698 285351573445084826))) (.seq (.seq (.w4 248481341017754926 141937525976143518 141796685392183554 192323604140725626) (.w4 288837833953837974 214945314014825734 127015804438380758 133915545077751382)) (.seq (.w4 190070103356277246 192464384575214870 285351573444298370 118717850442208926) (.w4 7568306033462674 113227572251656881 116744939980398202 97607257294835670)))) (.seq (.seq (.seq (.w4 55944240595245023 119845120507847106 211321322389831894 305477292109404018) (.w4 195701363990926710 189790290647651634 59183431821366618 59604149627586190)) (.seq (.w4 300407791965116154 146021361365230042 25125810069378310 120123365499011478) (.w4 117307610773496299 258998724648963474 8659708596784374 190212511572755218))) (.seq (.seq (.w4 206956278420409170 189366746800398254 301680111616068910 56374487895871042) (.w4 241857947358793146 214985303146038494 215540857243502582 235955635813032238)) (.seq (.w4 305474423062207602 59183182702513494 58478215351961230 300405979278543542) (.seq (.w4 123504729080532334 58759698918744158 118718288658634490 9078764323672118) (.w4 19210712267423750 37084656747087174 19246085618597910 0))))))))
def a4 : List (Nat × Nat) := [(582,50059274763918153559905222087218658825210795376698),(1736,149916136770212032610377903),(7,33617481542111850868313886384471206380403194748937),(119,66465963829106269426203789569172946963),(122,6490846480831644696331515228135456),(2166,105563719729171),(1513,5352761453101120490710849311155827574410919980),(927,675159765210092676090663844933801947824147),(53,31425407666318772580392963405046870842649486819347),(1527,145079990697831005414760593),(136,3163285574062854426089647336501443330826506673185016242195)]
noncomputable def s5 := ReplayFast.carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s4,ReplayFast.get4 s4 0) p4).1 a4 = true := by
  simp only [s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : ReplayFast.Good4 f s4) : ReplayFast.Good4 f s5 := ReplayFast.splice4 h ok4

def p5 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 283375248483615265 211321321291878338 78890438368499570 108728499493604614) (.w4 59746192745498258 248475658688988830 195701256572573342 8655435256340971)) (.seq (.w4 142640448813342510 46937380495229942 193312262596920582 189366617939449210) (.w4 192323565483136278 300407899339298146 2642747196514778 226236936428003633))) (.seq (.seq (.w4 214985303146038494 277191603879609618 190777484673360282 101964896578899322) (.w4 92818175364238122 59464533084669570 248481341017753238 58901475974122934)) (.seq (.w4 203726222633272966 136591511463333166 32299530605495386 47499222295184450) (.w4 141942404933025806 142641127615005219 64672649136768898 251998352253061946)))) (.seq (.seq (.seq (.w4 193444839791855338 195557748782991026 118717850438276402 118997276762903898) (.w4 101225519140636654 71428005628152566 55944717187456939 214985303378956246)) (.seq (.w4 302665089271923986 2607348121541170 19212847115471038 53270125073204782) (.w4 211129854919230 283375252788805926 63125095129089114 59183182702512022))) (.seq (.seq (.w4 58620125366388366 58759698918737534 206956287010605750 304916936240078766) (.w4 189366746800397206 121950198687698358 238761305972080886 118430877775627334)) (.seq (.w4 300546197029847050 190212511747612642 122236386478462222 2644641335026010) (.seq (.w4 122089773305371829 95218229005058266 134197028659595254 190069635204841982) (.w4 206956261240018206 189366746800398254 304916936243350830 219029308065912250)))))) (.seq (.seq (.seq (.seq (.w4 5137181595765394 9500963736847422 24277996278448438 219061734098406730) (.w4 113227580841596446 116744939980397674 190212511747608578 77341127693112610)) (.seq (.w4 59182985096793242 136876512586040974 102533232605597014 97607763979339426) (.w4 128704512671815658 118717850442210198 190492552293979806 226482987752822442))) (.seq (.seq (.w4 9086847285133458 47217429490893094 135461016048305466 200486584534636538) (.w4 190066057594738666 59746192867661078 248475658688988830 205130668292380318)) (.seq (.w4 142928241833612990 300413474068567334 19216897130438574 633570237513803) (.w4 287182762800908274 101970415723419438 58901475757590162 203726222633272966)))) (.seq (.seq (.seq (.w4 122234131617878070 204849674499989850 38814592441454558 44966969751045425) (.w4 122793787434926094 71708655956559075 241895562549071250 5427088505904377)) (.seq (.w4 122097152166527030 190071860022549686 59183225733977374 203726222633272974) (.w4 300407791875723318 204708911148900826 204145540230747842 214416360649756066))) (.seq (.seq (.w4 56367548147109886 261848322924547362 42433802298261658 25543869169467578) (.w4 230883502539211474 123221750785314290 87476159516315530 46095661414943646)) (.seq (.w4 98447056568653378 190212597604224246 92537203020338466 94084903004342422) (.seq (.w4 58619373715654290 59604149627586174 248475727326287610 205130668292380318) (.w4 195701729073632554 136873020796903914 128713141426921946 46126791283250858))))))) (.seq (.seq (.seq (.seq (.seq (.w4 9084854412712229 118430598598688890 46514047035442494 189931040930333922) (.w4 55946899156833566 76493593097574351 204005902235143458 355457979973894)) (.seq (.w4 287184016931094814 122372429485377590 75511467327821082 206956278420408470) (.w4 118717850442208926 300409982265795050 135462209926274990 261039086504583642))) (.seq (.seq (.w4 220465595593982237 304065531966193670 63126568352681458 285351573444822674) (.w4 118717850442208926 190492552312201562 292142071429795402 500537675685857)) (.seq (.w4 24558693889148218 139964246113589898 292104275806455858 135462210049480258) (.w4 2605050188470222 190353257828388426 59182005858538770 59604149627586190)))) (.seq (.seq (.seq (.w4 203725097269663482 204286282057322550 305476690818176698 204143903892508638) (.w4 285354425532088866 217515876567777355 215965809843702686 38781096014714434)) (.seq (.w4 113506869673920954 102529062060755794 285351573445346978 203725097272937774) (.w4 204849674392375350 304909948328547770 190492552308001522 251998183641421482))) (.seq (.seq (.w4 95210751508814678 17522365033549298 146021361365224750 98590242169885958) (.w4 73959844959980886 64676586637855630 125611114142959338 261848978739402166)) (.seq (.w4 24277991983350966 46095146161343818 200482564484695478 67632053492193258) (.seq (.w4 135462497625643046 215966076127354102 190353257828388182 68329976959669522) (.w4 59182005881473174 58620125339387534 59604149627586174 206956287010605750)))))) (.seq (.seq (.seq (.seq (.w4 146021361365224750 204708911135397126 305476690809394882 71427907000930098) (.w4 300404248443167194 19216897187975134 113229397700548603 101129005929534938)) (.seq (.w4 144189119577005994 203725097272937774 71427906911539254 14714146955954930) (.w4 118580029214629782 238769913119441978 43419140838463550 212130586231978))) (.seq (.seq (.w4 46515176611971074 260860699257537778 258605442056785190 190212516045063394) (.w4 192605122063832334 59183225662932886 59322666055304846 189366746800396026)) (.seq (.w4 204708494459866414 136876529766438594 98590242253513178 190492552307998794) (.seq (.w4 14748842550433450 290412582507184213 51443204868604594 55947423181250430) (.w4 46099488219663658 67632053494289986 77900049023571882 215962124831492530))))) (.seq (.seq (.seq (.w4 2607274995944178 142924887464157674 205130702706773810 190353257666778794) (.w4 77337335116662882 59182005881474202 58478215355893390 96477367241870178)) (.seq (.w4 285351573445084826 248481341017754926 19251630547080862 143203974355422205) (.w4 125469659381006411 63124420708735598 203723830198732434 195136150585937974))) (.seq (.seq (.w4 97745576809240571 289747682979416970 55952430931319561 45253693259587626) (.w4 108723173757485130 285351573444822674 118717850442208926 209212652603122010)) (.seq (.w4 128564312120694146 2577301608142126 212267397475928258 35680726543697910) (.seq (.w4 122797188812703030 51446039672168899 123645500694007142 143483031352318970) (.w4 228631037187921810 289752145452533742 0 0))))))))
def a5 : List (Nat × Nat) := [(2170,4564052254082639244231565225361427),(2026,145080433419688774443999389),(1556,9330534883349841641499143724736588),(275,633896332106976425372492759059),(312,47688630494609404604204216423341727763),(1718,145080433419688773705801873),(1514,8681453204145764093929839429517356),(1853,46408029798458606749025049540624534532115908902931),(136,4178671602125213886464135853760531),(1534,306287530997177094614117717251036704776211),(18,675159266749594257351637490790224219439123),(2160,24106326665706004054473548052513007422031895737714994590384147),(2058,5883566354788836627829556454704347930051881127431100495821166021199843226167455177351824998241950484240011596166443889910797656884666372)]
noncomputable def s6 := ReplayFast.carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s5,ReplayFast.get4 s5 0) p5).1 a5 = true := by
  simp only [s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : ReplayFast.Good4 f s5) : ReplayFast.Good4 f s6 := ReplayFast.splice4 h ok5

def p6 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 2605024636379585 136728095618041158 193302946698952706 10350113299305850) (.w4 283384169140388146 101966928275379546 122232310430501906 208930756719616346)) (.seq (.w4 197950973385971510 59464533212075802 102536531067733654 203723830199256738) (.w4 285348880621703222 78886594286624811 241689070210452742 17951294819469302))) (.seq (.seq (.w4 249603890629119310 59746192921928122 108726085828282014 203723830198732434) (.w4 14745874886496310 97745576620919953 67663947829545866 226517307532706049)) (.seq (.w4 243127625458975006 190069811348965102 59182040323396886 203726222633272974) (.w4 300407791875723318 128710809174876634 9360496866264351 2041795471808466)))) (.seq (.seq (.seq (.w4 67626070445589790 189929168296808202 208086417510569246 59322666055308718) (.w4 190776664307078894 189788237634019254 249603718950884710 59746192921928122)) (.seq (.w4 304914144595609246 59041182500069722 146021361399568122 283695258017404166) (.w4 212306227183296777 101966490100504686 285351573444822674 118717850442208926))) (.seq (.seq (.w4 208934106789907858 775517551433526 258606236522317106 241437349673111026) (.w4 190069540790278034 59041182493775134 208934106789907858 195279615386523446)) (.seq (.w4 206534074545539766 285632554658895594 248481306492210546 206956295600802658) (.seq (.w4 118717850442208926 192464397460381614 47470262518617354 226518419888211274) (.w4 44690696069776950 206538068986626114 3029783861597930 121113325543561590)))))) (.seq (.seq (.seq (.seq (.w4 59746192973434262 192464397460375198 195279615386522890 59322666055310230) (.w4 146021361399568122 9048928193811718 2048280868619758 77900263579387446)) (.seq (.w4 128713089807224586 190776664347312214 122380087581151026 209209972542477818) (.w4 19217017464231342 190212498862576998 108723173824861458 59746192745498258))) (.seq (.seq (.w4 59322666055304862 300407791965116154 146021361365230042 83108000521360646) (.w4 60449046104737806 135182182330599818 289712206457143818 291543812493220838)) (.seq (.w4 120123674882936886 37084562264327863 492604831629354 9922321504338214) (.w4 214843565007898674 195704799840900674 77337554278356250 82686403347416722)))) (.seq (.seq (.seq (.w4 58901475758114466 118720779666654854 203725097443074394 120123614753394742) (.w4 133912255019386551 76352421815060530 237636320944786726 190778124603957242)) (.seq (.w4 235950726685595630 77338915662142578 59183388859632466 58478215351961230) (.w4 96477341471279698 285351573445084826 248481341017754926 123502925046290078))) (.seq (.seq (.w4 139686125467929962 29631471277900614 297739331795911202 283692492077993322) (.w4 211538094136849 226940636683501570 283660760781619986 203723396471658994)) (.seq (.w4 29490295750462766 283695339625189162 71427284205379297 206956278420409170) (.seq (.w4 189366746800398254 204149032185826606 254244800495523791 77901376013011038) (.w4 193731696367963906 215548304857564422 251290490152231214 122379065349441598))))))) (.seq (.seq (.seq (.seq (.seq (.w4 189790385190934070 85782323163895130 59041182460742442 82685059022260234) (.w4 59464533085718178 304911460325983894 10207155250207638 58759698918744158)) (.seq (.w4 118718288658634490 136591971065204790 204143955282169730 283693436858598218) (.w4 215545285444574917 305477919119974702 59183182702518266 58478215351961230))) (.seq (.seq (.w4 96477341471279698 285351573445084826 248481341017754926 204145505873893022) (.w4 82403983628867343 189366746721225274 82832053235453294 111400467365169474)) (.seq (.w4 120827486811136270 29629469721563010 221069442297959862 211538094136849) (.w4 226940636683501570 189790290695099754 118430898352131490 78742627082371366)))) (.seq (.seq (.seq (.w4 190071804405154706 59182474117059870 203726222633272974 300407791875723318) (.w4 270890710689194458 125330347668740057 70684681896218 55951417497158970)) (.seq (.w4 215404844305684618 190212515997619642 59183577816566342 58478215367296654) (.w4 59604149609106274 206956269830211362 189366746800398254 120832439079472430))) (.seq (.seq (.w4 122799688567292194 168539341269337350 167271695534723782 165582897212625666) (.w4 163894086005363490 162486754070303562 160234992909620078 158827660973904794)) (.seq (.w4 157138875536577490 155168589352997878 153339070721889326 152072493454791778) (.seq (.w4 44688771935179890 137715757812220222 200768162661732062 72558926311788726) (.w4 251292903808112102 214843573558642814 170508893983281430 78744813130946266)))))) (.seq (.seq (.seq (.seq (.w4 281832191470671854 190770737279737542 185145837687999866 207661911469398626) (.w4 139686185644269438 204427431844056874 149820934196106522 147567781427220626)) (.seq (.w4 146301088195481686 147006497918620938 77341041758901518 59183388853209898) (.w4 58478215351961230 300405987868740450 186694735960416730 120826902766361494))) (.seq (.seq (.w4 19210978573222726 58759698918744158 118718288658634490 65198487419162678) (.w4 118574961116781054 4574219849507302 9922003667062054 298864897752106170)) (.seq (.w4 251295549619111934 200062074207279718 60030326429127962 82685059022260038) (.w4 59464533085718178 248481341017753238 58759698918744158 118718288658634490)))) (.seq (.seq (.seq (.w4 138841709294587958 141940008508659398 273248583452762599 135461715901484774) (.w4 76774629986340134 77337034464759126 82685076202653410 58900599584786082)) (.seq (.w4 146021361326556806 138841709228791046 251856213353797498 196683180527389222) (.w4 116744377496570426 195558977168805890 197670134046986206 86062986524004203))) (.seq (.seq (.w4 284926655097146954 78746458122421814 43980768016537562 68330874714658074) (.w4 97041610030516374 64249186781955714 61719842023085754 122800710842914290)) (.seq (.w4 123498947825699818 102527571936351810 305478301295511202 142924891856637746) (.seq (.w4 29488775287608614 58901475974121142 118718288585623174 120824038020026422) (.w4 61757281346060834 135462209875150981 61755825265116890 0))))))))
def a6 : List (Nat × Nat) := [(1773,675159266749594257351711277766519057661971),(104,306288361926978306786396387544236579725331),(480,84410744655738230039914248796270870547),(21,36391693540178913445033872306766864403),(136,510079053441203694300878331923),(2058,8884304531236441436192964160438326),(1523,36890458391121672461757106812497428499),(1570,114901268542780460273396300017605738031754236775395798174115575543870794227731),(1370,174243349440278581927241345283470408392723),(429,4178671602125213963025329519058963),(2169,2620617986732245016089396406564838561923981331),(438,13639299982893106250677266831013727265419374031572448095420786486362234899)]
noncomputable def s7 := ReplayFast.carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s6,ReplayFast.get4 s6 0) p6).1 a6 = true := by
  simp only [s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : ReplayFast.Good4 f s6) : ReplayFast.Good4 f s7 := ReplayFast.splice4 h ok6

def p7 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122802776579053121 190492552210489834 60451082850602890 59041182498752662) (.w4 206956295600802658 304916936240078766 189366746800397206 29626141206973878)) (.seq (.w4 73078846010753314 209351104952469818 241402514348250538 197951007736142842) (.w4 192853234813441818 143485999041419258 120685027012315530 269726813121615770))) (.seq (.seq (.w4 189790385135091786 59183431795545434 146021361326556814 208930756546204934) (.w4 204424936422971194 125897141662154827 63128166150084603 86070180507065703)) (.seq (.w4 125048675248180582 206956278420408710 189366746800398254 62384124306722094) (.w4 3450299773552630 10625961700429094 190775560347648010 190212516045062218)))) (.seq (.seq (.seq (.w4 59041182457599250 146021361399568122 304916936240076038 204424936504760126) (.w4 137431512633215007 117308259331411770 71712229333339578 118430701869010390)) (.seq (.w4 42291625998090522 73117297938994546 190212516045067954 59183225616012562) (.w4 203726222633272974 122234131617878070 195138916652491098 73152044241458994))) (.seq (.seq (.w4 219621136238183749 135461540072456610 86063596341104202 229334342285068690) (.w4 190777282659290222 73121841964191626 303787909600451578 208930760925449586)) (.seq (.w4 29484815223166746 189508910046055786 101966928275248402 102529062060755986) (.seq (.w4 59464533085718178 118720779666654870 203725097443074394 212408641813418038) (.w4 1900117178915726 98446137506598870 259593877407075722 189790290692481018)))))) (.seq (.seq (.seq (.seq (.w4 119988014149340562 248049825407631614 16255616021370546 10766432924009426) (.w4 283375252778720974 19212069470798670 128426662647502390 100560704464426958)) (.seq (.w4 253969918155228818 58759698918741350 59322666055310230 203726222633278578) (.w4 39199013488234550 27662077526513322 142641166163185082 241865253061467342))) (.seq (.seq (.w4 122794547623430134 215546006918472046 253967169434231086 63126645671402610) (.w4 58901475796257618 59322666055304838 248481341017755026 61998525137489334)) (.seq (.w4 285351573444822674 203723293408824622 190212954183237634 493644245699970) (.w4 10484949583331634 3735773319208822 253996568415110234 302941363095277525)))) (.seq (.seq (.seq (.w4 278174090529540078 259596269533861442 108725578959361330 59746192745498258) (.w4 118720779666654878 248481341017755026 204145505873893022 298862634358972131)) (.seq (.w4 121394529979402230 59183182702517986 58478215351961230 96477341471279698) (.w4 285351573445084826 203725097272937774 121673788709605430 300413474209336582))) (.seq (.seq (.w4 235952977174765283 274092385440175890 117313185672923342 108722778603593722) (.w4 92818175364238314 58901475757065858 203726222633272966 300407791875723318)) (.seq (.w4 121673788644991450 274514486359138019 55947414508998614 46936362651027010) (.seq (.w4 97605573497526166 193449577087309378 190912591422101482 35115092378062782) (.w4 121675309210733986 277464454393693138 32159626372384058 492617723609526))))))) (.seq (.seq (.seq (.seq (.seq (.w4 10768296907440134 3730945979253034 204427431722688374 58759699011278110) (.w4 59041182456547074 206956295600802658 304916936240078766 189366746800397206)) (.seq (.w4 19211575657827766 263678412626100259 301248694800419474 288023670113504550) (.w4 116743943505903902 287184017006857478 190212515979527246 206956278420408066))) (.seq (.seq (.w4 189366746800398254 119988014149340462 204990398837359438 1200600302948318) (.w4 10767871711675411 125617401744006522 143908065537362142 59183431892800794)) (.seq (.w4 119988014149338766 211323783381844814 142924891611010626 102527296906269990) (.w4 285351573445346978 146021361365224750 218362911802365190 204000426037674938)))) (.seq (.seq (.seq (.w4 301255974860162614 284227249745366414 189649570384118230 59041182493775202) (.w4 146021361399568122 304916936240076038 204286281908686162 1200600302948318)) (.seq (.w4 284255128605230346 123219942412845745 104640992019815530 47506858881125622) (.w4 300544912825713354 190353257658646834 255972120317594326 3309519350863993))) (.seq (.seq (.w4 255931429774631282 215406476461018890 141939570377688082 63126568352677922) (.w4 206956278420409498 304916936240078766 189366746800397206 1232039313870162)) (.seq (.w4 190774044275843553 79308738032083427 128573009501949702 117311175691929582) (.seq (.w4 190773395778116818 120121634655214803 259591386328796654 47085157415322578) (.w4 493051526841354 193449576882044934 10485271504819502 3730946030115722)))))) (.seq (.seq (.seq (.seq (.w4 190212953988734838 61997975430039298 300405970688347154 19211575657832922) (.w4 209071915012527934 208086417517647674 59322666055308718 248472072481475990)) (.seq (.w4 206956295600802658 118717850442208926 103375139460980654 8659038602595722) (.w4 211383538883482 301248656110977322 212308713920990706 190212511747607814))) (.seq (.seq (.w4 59041182493772954 119988014149340562 3029783941945138 121113325543561590) (.w4 59746192973434262 192464397460375198 195279615386522890 59322666055310230)) (.seq (.w4 146021361399568122 29766015404938502 135430861950353954 216806605494880130) (.w4 14285351417741770 10766424302092546 190212515874930986 59041182504523022)))) (.seq (.seq (.seq (.w4 206535925905039706 229331829736675062 122374942210331950 59604149627593146) (.w4 189508901617734930 248477995152250362 206956287010605750 189366746800398254)) (.seq (.w4 19211575547202862 203613157616062458 62418993862220101 118439789831587830) (.w4 190776664117679770 197951011882344374 208930760843403706 1202657596610330))) (.seq (.seq (.w4 192740576677397326 63126637071897866 102529062060754626 59464533085718178) (.w4 118720779666654870 203725097443074394 287843935571873846 136590089931787486)) (.seq (.w4 203725097269663482 135706160903950390 212271013831710746 143626435937896438) (.seq (.w4 8659308014046610 241723115318611166 63126568352548854 206956278420409170) (.w4 189366746800398254 304916936243350830 113899190326335282 3064899507789926))))))))
def a7 : List (Nat × Nat) := [(590,8600239382181524080090726153912339),(1790,1188563286501187720307465740434),(18,175868431812634423273837488044024484170065708572852243),(1534,82416902662055414920451436483990151184),(1881,165630253671049930323640458),(136,7600770196930595905555),(8,39050636428434474990124990110034673683),(860,10060572873644149184668414765269011),(278,653379533467965856776961533772562801254416),(1717,386597160515768363672475846090447221162003),(21,3126651601425142124436081888327252856665437449518313529360)]
noncomputable def s8 := ReplayFast.carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s7,ReplayFast.get4 s7 0) p7).1 a7 = true := by
  simp only [s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : ReplayFast.Good4 f s7) : ReplayFast.Good4 f s8 := ReplayFast.splice4 h ok7

def p8 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 97888990017552469 9925719038037386 42291625998090502 190778901972716906) (.w4 190212516045063258 59183607904277778 59604149627586190 19219972486925714)) (.seq (.w4 209071915012527794 248477995152250362 206956287010605750 189366746800398254) (.w4 291822658032209198 115905578839116254 2047605260129838 97745172948389474))) (.seq (.seq (.w4 241716939159182030 101970115138622746 300407899128530578 195279615386526170) (.w4 59322666055310230 146021361399568122 9218629867869446 190775560347648010)) (.seq (.w4 192740576747393010 62389269583959314 3451927566157814 63120856094280998) (.w4 102529062060756150 304916936185022114 209350748588671522 195279615386523442)))) (.seq (.seq (.seq (.w4 59322666055310230 146021361399568122 248584966598235398 355646916329734) (.w4 137431448083435066 270573716403460370 137576716803448150 209071580048461614)) (.seq (.w4 195138877908391342 189931122607194146 59183225733977374 59322666055304846) (.w4 122234131707270906 203725097443074394 204421788275511350 238347192531785386))) (.seq (.seq (.w4 115901052039924378 112805448881375222 122091237973888170 10344826026132014) (.w4 8937111830986762 190353257825768730 59041182505438034 146021361399568122)) (.seq (.w4 115901051950273798 120691564156358618 301674724598714186 193163776922386531) (.seq (.w4 70379520722418 48062451439960642 139686310183372378 241716741557127610) (.w4 120686598979133434 91834018025113866 189931122566563830 101967134431188258)))))) (.seq (.seq (.seq (.seq (.w4 204424893415491218 298865181307767262 291539517512157878 115899114864314962) (.w4 300413473958989786 303788442194482478 59746192921919522 146021361326556830)) (.seq (.w4 204148435016160518 43841009850288395 8655628493848578 121951213475397690) (.w4 288022192897329974 113792708327577390 277186308097906378 189790307872347494))) (.seq (.seq (.w4 59183607898901330 291543945681897102 206956269830212178 146018767163301806) (.w4 88884891612026118 141798841630134234 86063990523008682 123219392749309042)) (.seq (.w4 197250026044721982 81419443884989534 298864343735273462 101967134430926826) (.w4 59183607914105602 59322666055304846 92966008196107666 300407705854740106)))) (.seq (.seq (.seq (.w4 304908354917829086 248472072481476394 206956295600802658 118717850442208926) (.w4 113759363366461358 271560240221460342 136590089801107934 114489983567208542)) (.seq (.w4 59746192745498258 58759698918737566 300407791965116154 146021361365230042) (.w4 1237682891068678 103515895251012609 115906111399726010 114071142498601987))) (.seq (.seq (.w4 10352853589885762 17101032955641858 108160507202438134 71711653929618922) (.w4 121394865008745970 200062074409785134 101970179563001190 59041182505438226)) (.seq (.w4 1202507322428818 58759698918744158 118718288658634490 142781719018410038) (.seq (.w4 300413474131214882 212435565191155 10485962978034054 88462159629848450) (.w4 286052417678019946 223427104469224418 59183607909256018 58478215351961230))))))) (.seq (.seq (.seq (.seq (.seq (.w4 92966008195190162 285351573444560522 189366746721228446 304908354917829854) (.w4 141798841614147930 1205058343999146 122098835945063695 95499175532365070)) (.seq (.w4 59041182493771766 142778218727678298 59464533308539426 141798841538905750) (.w4 189366746842077162 285354038890794286 215121375470130858 6551206222172118))) (.seq (.seq (.w4 10766424302092546 90848812754075946 190212511652979014 59182392439277666) (.w4 58478215351961230 146021361399568122 2044355151336710 300413474007617090)) (.seq (.w4 75087574364557246 5708512012471638 492858240729186 2041013566242822) (.w4 201049629003157058 44122484827003123 226517260467896322 190212511750095918)))) (.seq (.seq (.seq (.w4 215158257341764882 200481447872110453 113789646113804162 102530754293075114) (.w4 1196382523164322 58759698918744158 304908354917829854 59181971641666958)) (.seq (.w4 215121604093216398 205269546040623162 190778833349975750 146022727134023614) (.w4 287744012018193670 207766984771051438 90852905737853030 71431317038899526))) (.seq (.seq (.w4 96197185051363426 58619996485912210 1196382660396670 304908354917829854) (.w4 277188747639328234 141798841625944314 189366746842077162 285354038890794286)) (.seq (.w4 224696545303041706 60871268178529250 205269451435737194 122233281246074642) (.seq (.w4 122091572942146386 141798841622798022 204140313255415006 58619996710707674) (.w4 248478609331521150 203721137375612982 43244860959301618 13723479220356310)))))) (.seq (.seq (.seq (.seq (.w4 302660231472940262 304911455833628998 91945911652390570 123218954661988750) (.w4 142646590687218850 100980537416556458 122096057024317974 190778730252275178)) (.seq (.w4 92541472319410110 59183607914105682 59322666055304846 1203851528441234) (.w4 58759698918744158 118718288658634490 142781719018410038 300413474131214882))) (.seq (.seq (.w4 60595203848642546 26673879479032851 123219358547247858 286052417821937538) (.w4 99437484699230142 297032493087005234 291542064480329714 114491976212747550)) (.seq (.w4 58619996485912210 58759698918737534 206956287010605750 304916936240078766) (.w4 189366746800397206 1196382657774114 136025198624940019 118289921241845258)))) (.seq (.seq (.seq (.w4 97887375005391142 288163733516520154 42291625998090502 192744373494420850) (.w4 63126555467912470 206956278420409170 189366746800398254 304916936243350830)) (.seq (.w4 9086137742890410 139823014680920070 304911455833628534 120685001292554491) (.w4 9086216177124162 47217429490893094 143200916523255098 113930739986011750))) (.seq (.seq (.w4 128569599225176314 192741186702217198 114492564738741522 111538194185787058) (.w4 304911305521958282 59183225836998034 203726222633272974 297065276527284278)) (.seq (.w4 185984855043411549 185286523558106454 182753231585875074 179093936626144302) (.seq (.w4 175856875606447046 186271389622932346 187537988364997450 188382366051275550) (.w4 172619733018153722 51868028860175598 1583817891838 0))))))))
def a8 : List (Nat × Nat) := [(21,381671340473090722937565414624793886968766903585226878),(678,79763131981392822992620680503914283153),(24,703210394360807695356570894355),(8,62265509237090356193124371),(1528,33898478257922715672302935528173625356),(1796,1020130602012541029475247407132),(2044,62267059119395060299587603),(1605,2832492760966870247495474638952583714901843987),(2110,859451978604850161897903796573405084342689375483692202312889343926291),(368,5374050428839086848783197496483104214538960806017540018772857574087867866983238675812828873006592611250289711893318893587)]
noncomputable def s9 := ReplayFast.carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s8,ReplayFast.get4 s8 0) p8).1 a8 = true := by
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : ReplayFast.Good4 f s8) : ReplayFast.Good4 f s9 := ReplayFast.splice4 h ok8

def p9 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 201184563882558913 42295092027132858 302661863663272770 169668106918499326) (.w4 167976392294339270 164597545815577234 161360489091240498 157982681993122254)) (.seq (.w4 154604874895528310 151649297442476302 149678912473338054 198653148997687438) (.w4 101548577016843658 115905578981330018 181203250873047318 251995805264188922))) (.seq (.seq (.w4 195420357180203450 195138877908391342 148552965321072626 119978822696898674) (.w4 189931041079230498 192605126361158942 146441834274164834 202877549964234814)) (.seq (.w4 189789229835292754 59183607867050834 58478215324960398 64248482408500066) (.w4 59464533084931722 118720779666654870 186697583629766034 189366746800397206)))) (.seq (.seq (.seq (.w4 258569988079687014 633651595125142 136867626207478486 123219358367291966) (.w4 285916937220853642 215406983189174134 38777539763312058 190074875180815654)) (.seq (.w4 59183607986591006 59604149627586190 96477341471279698 285351573445084826) (.w4 203725097272937774 144329831390318646 300413473958985762 39767572760921167))) (.seq (.seq (.w4 8655628264341798 136871135290130490 3032747388241910 197955534540969874) (.w4 195279645549862838 115898505117898546 248472621955485702 114493058658014486)) (.seq (.w4 59746192745498258 59322666055304862 146021361399568122 300407899184108806) (.w4 240597879965721050 135321081558534198 268747174259662418 209912856823139822))))) (.seq (.seq (.seq (.seq (.w4 101405133597510914 65515132704987342 58900599583737474 96484668824684166) (.w4 198234810455099034 47362492202030782 71908529340426 207945736018789546)) (.seq (.w4 71573201317203250 206956278420409170 195558470425186358 118718181208431098) (.w4 76493202311518415 139831892422631558 238764836251700470 210473216871438966))) (.seq (.seq (.w4 143207212775839558 8240442432363978 351863092347010 204844704978504666) (.w4 287465491995760326 189649570384121790 59041182493771926 122236287651092218)) (.seq (.w4 207943348033233242 233982042361763374 118718181036594846 2047605507202990) (.w4 190493995314122306 66219683434371279 207244148620855350 223424394365177122)))) (.seq (.seq (.seq (.w4 125328174342144258 121673964715186130 142219585026852078 123641463484123134) (.w4 60871323861849374 59041182460742482 298865361848962450 206956287010605750)) (.seq (.w4 195560798297460790 200205294368527874 297314242912521518 106758093076895278) (.w4 66258518634860330 72076037529861 138565199391035350 121530508506761742))) (.seq (.seq (.w4 295586674980886294 91129858212304494 113507144575951166 136591700360890002) (.w4 47219057291731263 299420714002487590 125331073446775310 121673964715052610)) (.seq (.w4 259030446203406326 101970115138619226 300407899128530578 59464533308547546) (.seq (.w4 189366746803406486 203724654962087350 206397829648160314 285348966530752770) (.w4 207945452410440666 123217344178325339 104780496967761922 76494490748262498))))))) (.seq (.seq (.seq (.seq (.seq (.w4 29485859002714174 297593759324638570 77339023089274102 59041182497049462) (.w4 189366746800396026 123506451358223662 285348966530752770 207945452410440666)) (.seq (.w4 50736522853450274 88602141195960622 250764824702422378 173463294496019241) (.w4 171772370293431406 174308604285883214 258610488688444230 33566206816621878))) (.seq (.seq (.w4 8942252906845086 299420155611255714 168538302867119062 166427184705246862) (.w4 163330856879067746 159671574804632074 156575255568388518 153056706687209794)) (.seq (.w4 150241879607939310 147849260699029654 150518806214545502 128430090132327914) (.w4 71567192591374478 209634912126438194 178668262362912594 181908729342268394)))) (.seq (.seq (.seq (.w4 185849486394070094 180079919314572430 190778738741940010 190212516115453222) (.w4 146301088195481686 147006497918620938 77341041758901518 59182143320426178)) (.seq (.w4 58759698891998862 121536126521249170 192464874187724566 211604506835359278) (.w4 192604623850378426 59322666055311662 195560519084218106 233982132581504514))) (.seq (.seq (.w4 118718181036594846 239156366693572526 259027366711984362 99718770605360314) (.w4 301534396248558814 300405970688346962 199783210647757274 59322666055311662)) (.seq (.w4 195560519084218106 200205294368527874 47895133719825710 120119740560113686) (.seq (.w4 76494649797575918 71709463511764950 122796836769957870 106049174493006662) (.w4 106892834785659666 136590089885521642 268325223694278914 114493264734259350)))))) (.seq (.seq (.seq (.seq (.w4 58619996485912210 304916936243349118 298862153422278014 206956287010605750) (.w4 198234720381898806 200199663638223354 230289905016048942 122093600199870454)) (.seq (.w4 300553713481613406 146021459972523650 304916936243352838 122377343024696702) (.w4 19216884343575990 268324729706190394 17099607231466571 214558125709918302))) (.seq (.seq (.w4 101402715535510150 116743943598968790 101970110781918470 285351573444822674) (.w4 118717850442208926 207948944371420562 287497317687820834 5708022324986029)) (.seq (.w4 142215294263165414 121670447168294378 259030446203406326 59183225734242282) (.w4 203726222633272974 122234131617878070 19217013258658138 142611033797889362)))) (.seq (.seq (.seq (.w4 54117247255519554 9079266725003362 123637889963330354 288169089125646650) (.w4 206822511722567494 297314247207360242 123498054520476966 122232310430501714)) (.seq (.w4 207943348033233242 59464533308544558 189366746803406486 203724654962087350) (.w4 285348880631792162 111679458794380746 287460007222512806 206817276136590290))) (.seq (.seq (.w4 297312301587306218 268319399822038310 114497087438525954 59464533085193874) (.w4 203726222633272982 300407791875723318 19217013087871450 9894998172309038)) (.seq (.w4 190212515874930978 226518153599549731 17948146547887674 38498989587628186) (.seq (.w4 352125045506230 287181942461893922 137154822249060026 301961092643229482) (.w4 189649570383990054 94226619818906970 110728949197637266 0))))))))
def a9 : List (Nat × Nat) := [(136,927828386804654099),(1587,703210394361023870885584592913),(1906,8670951586225822359571),(72,86444025845548025152430094),(786,717039352900540363115440256333046743507627082806739650229826338557068478234386447)]
noncomputable def s10 := ReplayFast.carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s9,ReplayFast.get4 s9 0) p9).1 a9 = true := by
  simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : ReplayFast.Good4 f s9) : ReplayFast.Good4 f s10 := ReplayFast.splice4 h ok9

def p10 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 122377355829120073 94368190438509318 207945662930160342 206956261240015438) (.w4 189366746800398254 110734386757307694 190066280828576149 300554074104337694)) (.seq (.w4 197390669050618250 58619996624592330 203726222633272958 199780487701663798) (.w4 301565839549599126 15833961951204657 226517831477690382 241861499187560918))) (.seq (.seq (.w4 305615280751581646 192323582662741962 288725936204745554 118293236957511798) (.w4 118438836533139922 94367361515331962 59041182486433146 197390669217335902)) (.seq (.w4 92816960027041226 285351573444298370 118717850442208926 38210491159123502) (.w4 192323582662741598 263675589753279842 252275897310318162 94088815790725582)))) (.seq (.seq (.seq (.w4 285351573444822674 118717850442208926 116745519832567186 123891874207179226) (.w4 263675483388713254 116749445436870150 300409973719633338 123751136549216730)) (.seq (.w4 223141471845023950 9219480168504322 42573100965496130 204849670188500146) (.w4 232568826399758010 288731197258798678 97610650252151882 93385665156024954))) (.seq (.seq (.w4 122379434663938822 189931041074910778 59041182486563442 206956261240015438) (.w4 189366746800398254 207948944371420462 17529790019764770 218780533995539870)) (.seq (.w4 233844590535970082 221874521055762558 189931122603657406 58759699008918814) (.seq (.w4 206956278420408066 118717850442208926 204286810355994002 121536079187744442) (.w4 246786065872393786 117308388280828450 304911331332917246 47506857890914650)))))) (.seq (.seq (.seq (.seq (.w4 218811938865348622 47077985030316001 239043399213187086 29486073645826746) (.w4 190353257828388754 261320565826327826 221736059696521121 59182731879320930)) (.seq (.w4 203726222633272974 226104080200044598 268356984976643338 134618111361358569) (.w4 164170952350437234 167553067430122062 169241977454924458 163331067331810014))) (.seq (.seq (.w4 161079310466618126 159531245337121594 157842447015154526 156294373296378758) (.w4 154464837485663154 152916768061723622 151509461896467478 149961409652921426)) (.seq (.w4 148976298772599942 147709700031190198 146865283689944962 138279055657731414) (.w4 64811548330624806 189649982660875546 146020927478370370 202315918578225210)))) (.seq (.seq (.seq (.w4 161783612121224018 135853048786392706 246786795807514530 189368078227020058) (.w4 252700347336791671 129132819673323670 153902003569499594 71991672942172078)) (.seq (.w4 227927942355422466 154887393579961786 66501575015339282 102952434166859410) (.w4 59745587154585218 146021361326556830 304911460160050438 192464874187724566))) (.seq (.seq (.w4 204285994309064390 197530942733358886 172620347187205118 118719091781601914) (.w4 121536079187485018 180117508955374114 135882592617175089 87477602654951706)) (.seq (.w4 243975997579136358 189649548868001766 59041182493772954 189366746800396026) (.seq (.w4 303368961476332846 285351367249300862 6516671429940862 10212145897211210) (.w4 135888786068543770 104503600388447738 189507454261201870 108722585293886734))))))) (.seq (.seq (.seq (.seq (.seq (.w4 285351573444822674 118717850442208926 19218198473548250 196965199996494170) (.w4 220926402591660158 129128825353734969 10207082326465994 247774341928523850)) (.seq (.w4 59183225616012286 146021361326556814 94373791102735622 303363279169067878) (.w4 19219375393148286 115904967943889242 222619088020773046 4440143633252609))) (.seq (.seq (.w4 118578105177678250 63126551172945174 285351573444822674 118717850442208926) (.w4 19214376148738394 284929944173254202 105063402058094754 140251673993610482)) (.seq (.w4 218776737274331974 117308259313324078 189508828538935630 94085628924728606) (.w4 206956278420409270 118717850442208926 121536079280803182 94370587209045562)))) (.seq (.seq (.seq (.w4 122097337012919142 100733443749386066 221877076559724833 250448375765736306) (.w4 78744813226102050 59041182500062978 189366746800396026 121536079280803118)) (.seq (.w4 246786065872393786 220648763233731106 120825317822368305 10344444005654666) (.w4 17381081959567090 226523638273081602 190075231532679954 59182937971561750))) (.seq (.seq (.w4 146021361326556814 120973038959662342 19214376147296730 6516753070233146) (.w4 10212145897211210 55806097283389603 246925901361646126 38351199688007818)) (.seq (.w4 300544912825320938 189649548742033702 59182937973790042 58478215368345230) (.seq (.w4 146021361399568122 300407899184108806 64849245482323310 29491279201505169) (.w4 221452416000396650 250445991989680054 104503600341258006 243689368689123210)))))) (.seq (.seq (.seq (.seq (.w4 92540703418945562 108721739221501846 246786065800695150 220612912955723150) (.w4 247914581344589658 114499114668726454 203723830198732434 189368078227017782)) (.seq (.w4 121536079107398026 197138623342515770 135882103005845553 243972119079887274) (.w4 59183577880272870 146021361326556814 304916936240076038 200199663561679278))) (.seq (.seq (.w4 217974716504154030 221734779908590505 29487512623452050 218784614244355670) (.w4 122800109461767734 100704405490046434 122096181582960474 190073543816057854)) (.seq (.w4 85785286798152970 59183607907551858 146021361326556814 94370587227264262) (.w4 303363279169067878 19219375393148286 54959424981803354 220469422545117094)))) (.seq (.seq (.seq (.w4 3315570988486006 145740345728109862 116743943508790246 63124536868408582) (.w4 59041182498753142 189366746800396026 190635291255311726 94370741752764078)) (.seq (.w4 303363279169067878 19219375393148286 123503247144591706 284085047722019815) (.w4 71708187805160926 94370844755168554 91694156859481995 134618274580991370))) (.seq (.seq (.w4 16681002560587762 7678295576748170 210191522618998970 247205404739043330) (.w4 79305894673318182 3311478036040602 189511697672509494 101966236692452622)) (.seq (.w4 59041182500063858 189366746800396026 204708937011629422 118719091781601914) (.seq (.w4 285351367344595374 107177698663399970 196260615891491099 118430697634205182) (.w4 145036718610120994 101967581161789722 59041182498753142 107211237972973306))))))))
def a10 : List (Nat × Nat) := [(786,581898014790416270697697533967),(1422,1058432775998398483),(1554,710615970556776010339729350675),(1856,4929086085769977042211240369430547),(1760,5192898564495133041571446101630995),(1569,653408611080845094298888243766830516281486),(1581,84743213936246022760154778191703031854),(1576,26255173898193848865436893517178871822),(1420,65892286682423444835131411),(2018,653408611080884709287356258494460569198611),(761,2119547166170803092475762887810318426695777029145106841132065332869981104829844387421516313288708)]
noncomputable def s11 := ReplayFast.carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s10,ReplayFast.get4 s10 0) p10).1 a10 = true := by
  simp only [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : ReplayFast.Good4 f s10) : ReplayFast.Good4 f s11 := ReplayFast.splice4 h ok10

def p11 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 304911498877275109 230042956029826854 200202786172243246 119987876448509870) (.w4 227892449825723954 232748390316579286 123498711599351305 303220085006698035)) (.seq (.w4 287323027894898022 225257451893100590 55661910993214314 45810329520768326) (.w4 211121265639426 10766755023757662 107175323535081770 192323565482476366))) (.seq (.seq (.w4 59041182504523106 206956261240015938 122236287651092126 202600919646806362) (.w4 303363279169067878 19219375393148286 246928365489198642 47084745338979930)) (.seq (.w4 351845909070050 120823801845062206 115900364751182722 199920873033245130) (.w4 230041603215924070 110410361408654518 203723830198208130 122234131617878070)))) (.seq (.seq (.seq (.w4 204990399103443290 200199663561679278 260724960199548846 211129894110546) (.w4 231970701551009934 38354648778736698 213174298412522 47078130926551042)) (.seq (.w4 192605122159910818 206956278420408214 189366746800398254 118580501660896558) (.w4 118571392186751427 19352111181504419 70718802690606 137853269684460170))) (.seq (.seq (.w4 229898370243825542 284927174858967126 189931122604054942 75511454443312414) (.w4 206956278420408002 190638233200300086 195699186544875182 197813551604766282)) (.seq (.w4 285351474716154250 75122252937500218 29486073645695673 65935515572175558) (.seq (.w4 190215655702725946 143485578365048098 229759922011835102 285351474716153334) (.w4 230044592342373946 42440343735804039 51440292899389454 119699486686774086)))))) (.seq (.seq (.seq (.seq (.w4 135321472399378526 238763440479608966 218776737143783550 71991595556605930) (.w4 123641463484124418 189649574679221606 59041182469133586 300409947908937466)) (.seq (.w4 204708911135400410 200765736125667010 229759922019440210 203721137413494262) (.w4 232041520375340974 38881384601161701 282812766717149206 139826618161103546))) (.seq (.seq (.w4 120685027013758382 143484852511776914 192605122064356638 206956278420409498) (.w4 300407899249905718 204286282074628570 200767999404089774 230041461507298894)) (.seq (.w4 200207785421376814 261848978732712482 190634719920194742 55949407431759534) (.w4 96625157096243527 135322185355168178 92538822319082206 204987843427765074)))) (.seq (.seq (.seq (.w4 238762856359201542 4439907419360550 239185545498137870 38914265570541798) (.w4 200766199780547010 206956278420409362 204849674392375350 229759922005287342)) (.seq (.w4 203721137413494262 300404755343941550 96619641472000474 292947373510166882) (.w4 11470120340888206 4433542378625666 86906586821625398 108725497350265282))) (.seq (.seq (.w4 58620533356824210 189366746803406462 204849674499989850 200627261915734446) (.w4 197813551604635210 285351474716154250 47048586827994682 190636974864008730)) (.seq (.w4 285105222846322350 118291695272136261 285067912348507178 125470363780713846) (.seq (.w4 496195427303690 143488545915601186 117308259352909954 75511467327819194) (.w4 59183388835514998 189366746803406478 121536079191024090 229759922171874054))))))) (.seq (.seq (.seq (.seq (.seq (.w4 203721137413494262 123497732481294254 135286564113681746 125469891085932706) (.w4 143209523442687038 146021459972523650 207948944371422470 195701501362905518)) (.seq (.w4 118719091735992706 19216777017235102 269972108406364610 239186254342854158) (.w4 118430697390280174 11476841966665742 38916335858686026 123504226397129126))) (.seq (.seq (.w4 59041182498753142 208508368012908282 121536079187613382 229759922171874054) (.w4 203721137413494262 232041520375340974 86943476149067257 26673987000409937)) (.seq (.w4 71432433750445094 118437002602547186 207943369278555778 200768158488270314) (.w4 123219143730206502 113930409305380370 59183607908862430 189366746803406478)))) (.seq (.seq (.seq (.w4 300407199277845726 229759922108174322 203721137413494262 209945734703554478) (.w4 6552971460411561 10766424302092366 2785812615987498 47500442118987849)) (.seq (.w4 74743378281962 39761679797649422 302519463947207798 2744688122339278) (.w4 190069901543017278 58620125374911774 204709022740842110 121536079187744446))) (.seq (.seq (.w4 108725832514082282 200768158488268210 198795174977017638 113933076430786030) (.w4 304911305534015966 99297378422033374 59041182486569306 195701256572573434)) (.seq (.w4 118719091735992706 19216777017235102 18373026378454719 77900529892003554) (.seq (.w4 143342878059466502 282117037943360550 189790385195647734 204708911135393942) (.w4 304489265043543746 304632652438378062 113789577384367690 125470883350515118)))))) (.seq (.seq (.seq (.seq (.w4 88879200857950630 106899427560459446 300407199209951218 206956278420408950) (.w4 136732876057284662 230041461507298746 200207785421376814 38352126482547234)) (.seq (.w4 26530457745948678 189790385046362570 204286282060338522 77900864917510603) (.w4 118296182245395822 57214163530619734 101261183490922954 118718288512616430))) (.seq (.seq (.w4 248584373899038098 9508544551911570 492600576116038 119697979046691542) (.w4 284927174858967166 77341058971669782 204849820361756078 199216567116301046)) (.seq (.w4 304632381846391414 303365679942800966 58478215324962174 92536983856941906) (.seq (.w4 208508715956380110 113930409305380642 114494119437339102 146021459973047954) (.w4 99299603189273862 195702557945438554 118719091735992706 19216777017235102))))) (.seq (.seq (.seq (.w4 284782675132324015 352223845614154 109427630153335406 122940980032507882) (.w4 136729732047637666 189790312166921498 303365890408778934 304911305519861118)) (.seq (.w4 208368214691226062 200769107526230482 197813551599785542 300404755343939978) (.w4 206956278420409362 189366746800398254 26678383913438510 88492383115218822))) (.seq (.seq (.w4 10767644354093053 19214376144539026 91800295110547906 57214163514362930) (.w4 113930478008867082 97888989912173010 71706946559610250 189790385121725062)) (.seq (.w4 59183607904275014 203726222633272974 122234131617878070 143626143864655214) (.seq (.w4 293195297422385626 135323018779397418 42433802558053610 222299129907708090) (.w4 232010132851466706 6595 0 0))))))))
def a11 : List (Nat × Nat) := [(396,945824578021034308961848508478),(1634,8043492026662078636051),(31,9998707313830313664531),(2024,316946804904888777987319816209),(81,19406546791422184988691),(2025,2596462903820493461279400364711955),(617,1143928535687993190542271176849),(1650,2453256217181711650194205237526278802709307409),(130,1109271653573455055176762392733),(2083,82211125026744055707721745),(1648,918981208870898969832292638188235286637346737584893170598086259581964615288086547)]
noncomputable def s12 := ReplayFast.carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s11,ReplayFast.get4 s11 0) p11).1 a11 = true := by
  simp only [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : ReplayFast.Good4 f s11) : ReplayFast.Good4 f s12 := ReplayFast.splice4 h ok11

def p12 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 200627416608479681 230041461507298746 190635162312971970 59041182500069806) (.w4 146021361399568122 121535988913083654 200199663642679074 207947075913291051)) (.seq (.w4 8938507718531855 123219933813342906 120685027013763342 97751319043711122) (.w4 190211068745420022 59041182504523042 190494536587092314 102533623454963934))) (.seq (.seq (.w4 59464533085718178 189366746803406486 246790197552289354 203721137376791930) (.w4 304802801855045550 86063308555487297 86911482943834642 61293579279993606)) (.seq (.w4 238761459390712542 121532608672891002 190492358871418574 238796919823602986) (.w4 17523120937043253 59885774957382162 261984670907305730 77337335177480926)))) (.seq (.seq (.seq (.w4 97040776788904786 197388057651906178 117168307824560902 63127109468756122) (.w4 203723830198732434 71990848275025974 119000458165062278 70641518447122)) (.seq (.w4 221593080343632514 125329136502900430 223985639187485974 59746192884700962) (.w4 59322666055304862 243696261891032302 229760076704583466 190494300192971622))) (.seq (.seq (.w4 59183431733548330 203726222633272974 71990848275025974 297415369082872154) (.w4 47506893297096426 211121304175534 189508910037926194 190775478883128594)) (.seq (.w4 44972625121347126 189508910232700206 190775478883128594 230182403910110626) (.w4 492604862432814 51440292899390170 240172176878142278 17948155162724446))))) (.seq (.seq (.seq (.seq (.w4 244957685216773430 192464324446328074 55946920496403750 191056342949659650) (.w4 151931300743287546 152916420168323778 154464515361412746 156294051172127370)) (.seq (.w4 157842112006132314 159530923213263406 161501187922006530 162487308145595678) (.w4 165582678166934050 203159690640167546 170790132744655542 157701194131247558))) (.seq (.seq (.w4 154323391328358766 167306330136842502 277605595624440505 916805984784258) (.w4 78323197680748422 150664100677489110 148412227832713382 5424717778325610)) (.seq (.w4 190210841086328894 146441834274166050 147006497918619710 68333842504160526) (.w4 71991921998366402 223986699900882218 59746192884700962 59322666055304862)))) (.seq (.seq (.seq (.w4 633522731811770 32727708957345102 128430433558659074 300411605739442130) (.w4 200768162783497234 200202781824588162 59182418387343126 203726222633272974)) (.seq (.w4 192462138307186742 19214376042304806 51440291869070602 75367177854714694) (.w4 119840348680296962 189790290692871454 233413580862623530 9788864023168466))) (.seq (.seq (.w4 177264306324313022 175716189656781734 174168124528595938 172760805478175750) (.w4 171634974289499206 71992862696341566 186268851297259266 187679906969752774)) (.seq (.w4 206397834003158074 32721940827018606 70375199802054 97890398585554238) (.seq (.w4 189790290692083266 186694151833847906 201049624683943270 102534095891141458) (.w4 192319588221651638 239888756192515186 59604149634275106 117168307904384438))))))) (.seq (.seq (.seq (.seq (.seq (.w4 61292277854175522 200768373080267534 200202781824588162 108728877646157094) (.w4 285351573444822674 118717850442208926 19214376042308054 261848395931622195)) (.seq (.w4 32722748134594230 8937116125954062 36106641264548046 189790286400128718) (.w4 55948973562598750 207943807537717718 121393615145604682 19216484871116346))) (.seq (.seq (.w4 59183431995433434 203726222633272974 61329983532109878 8939817871281729) (.w4 221591177770765602 125334019880716278 59182040323396886 223993018043926158)) (.seq (.w4 208367961214098278 59604149627590438 206956287010605750 189366746800398254) (.w4 190492359038537006 61291762635445546 262828159516580483 127020683772891782)))) (.seq (.seq (.seq (.w4 166006063006290594 78325452570693342 160656857489279118 170930784328553178) (.w4 172197258522464794 173604577572491742 175152642701070770 176137757876359554)) (.seq (.w4 177967289391583570 179515345930752290 181344894625845494 150664684807065806) (.w4 183175671682241630 193027764020646054 204562104853532822 32721670225989770))) (.seq (.seq (.w4 70388315394170 14285329701212266 147423955763266494 244819185377148934) (.w4 192602909980951038 146301088195481686 147006497918620938 60874755621328142)) (.seq (.w4 190775538996153726 197389638332256978 186267421071971674 188382864267089094) (.seq (.w4 212167534160188658 186697579107128578 238762250764359014 229760076638133006) (.w4 209775619595766802 59183225648384826 190492109713114766 61294906641815318)))))) (.seq (.seq (.seq (.seq (.w4 121393615140227846 208508947883955498 96477367241870178 285351573445084826) (.w4 118717850442208926 204533157692776794 775067702598030 24277992006811662)) (.seq (.w4 75369187880797622 18368907370105294 71430677114980518 190353257825373762) (.w4 121529645206148446 304768738397984338 200768373080267534 200202781824588162))) (.seq (.seq (.w4 304908354962396454 59041182500069722 146021361399568122 61328231119656198) (.w4 204569930303348997 493579828266310 248613045918826498 238762250711007290)) (.seq (.w4 189508824308319798 121532694739359006 136593169468560686 246790197552158486) (.w4 190634741401980282 108728877646152226 285351573444822674 118717850442208926)))) (.seq (.seq (.seq (.w4 244814490983766659 142498173744383454 67767044205776714 26535340957702998) (.w4 18369332585234494 118718288512485358 123360113066579294 26570014282024174)) (.seq (.w4 204562976738841909 493605589418958 248613045918826498 36099975366378542) (.w4 198795965137882602 123219083592406558 115900583771049126 243688316371800026))) (.seq (.seq (.w4 190212498862575402 92540776435619086 94226860214388630 59041182505438226) (.w4 304909553135322902 197390140850244990 208508947906104070 96477367241870178)) (.seq (.w4 146021459973310106 229760076790699270 118717889073978214 19216777017235102) (.seq (.w4 79588953636184534 263251445616414430 10627125690564898 139681968010233682) (.w4 189509270888448938 121528906460239198 65978134430160174 0))))))))
def a12 : List (Nat × Nat) := [(1354,711610524714131475),(2165,711636912993198099),(644,151399326429303122139612153437608926901831742601013239339022516243),(124,710615970556776011439375228947),(333,61147084269006323685137143897197510675),(1731,711594032039714835),(468,558175213617838860875414531467512472897450076648563331871326365173344361839208743989911117840)]
noncomputable def s13 := ReplayFast.carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s12,ReplayFast.get4 s12 0) p12).1 a12 = true := by
  simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : ReplayFast.Good4 f s12) : ReplayFast.Good4 f s13 := ReplayFast.splice4 h ok12

def p13 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142500286876422089 252697890765081858 59183225676827358 58478215355893390) (.w4 94792722382915574 223986742994341354 200204894831713126 59746192884700962)) (.seq (.w4 59322666055304862 146021361399568122 207948806763255046 86070029055525410) (.w4 13441965718832470 21329320887918758 47078139406385166 142502580342954082))) (.seq (.seq (.w4 248795002391827750 135180773540437033 252697877697600414 75509581751459094) (.w4 59041182468344658 122232293250108102 223986743000763774 59746192884700962)) (.seq (.w4 59322666055304862 200908543641720570 118715776066853250 304773140890195614) (.w4 94794135170911570 117167732301301750 300413474050346954 190634741233424150)))) (.seq (.seq (.seq (.w4 49193604318791507 55241081445615118 353469374465346 32863210748575750) (.w4 189931122683746678 192464307266458890 123500910748308774 37650909572170990)) (.seq (.w4 47219057291724043 16536725953255718 16575470825837846 50034717628236449) (.w4 252697877746877846 23753142798191426 118431320338013689 23855315935239482))) (.seq (.seq (.w4 21330489115870638 492604831760678 9359337189343234 253682932891451646) (.w4 206673506434353354 65939144731596522 117168299325853650 190212511685741830)) (.seq (.w4 74664113148069986 97040300014898154 229757658498795138 246790021363996138) (.seq (.w4 208508947883953530 96477367241870178 285351573445084826 118717850442208926) (.w4 29769747732701654 125328921754540814 19217013152224550 142183624524767706)))))) (.seq (.seq (.seq (.seq (.w4 226490933356208438 17521823921275138 270008485893439786 128432087191591042) (.w4 117167045080978958 189929065292171254 101966094926943518 59041182498753142)) (.seq (.w4 207943348033228178 223986743030912294 200204894831713126 59746192884700962) (.w4 59322666055304862 146021361399568122 300404755268048134 123504582879420886))) (.seq (.seq (.w4 135182040569908483 51439962425986390 15980321340460362 218641931117991278) (.w4 14286141425910702 10485271447666702 29769554350514186 189790290692085094)) (.seq (.w4 59041182469133662 121532600209315578 200767849144456982 121393615145604690) (.w4 285351474716153130 119988009592493626 302524024119335694 300407899083441266)))) (.seq (.seq (.seq (.w4 29773415540919678 109847591998619951 91870087106464306 272680629682638801) (.w4 79168962737668566 113930478090783282 100982135229845058 125329626107680966)) (.seq (.w4 97041992235682374 223986743000763794 208508947883957094 96477367241870178) (.w4 243696261894178458 300407873402506462 108721494367996494 206956278420409170))) (.seq (.seq (.w4 189366746800398254 33009184028560686 142783965223130462 10625691128365902) (.w4 190488776945639898 302524024365880618 47076692011975786 294493716255671602)) (.seq (.w4 33009183946643178 122794813662101514 243687869605809094 190632632563999190) (.seq (.w4 189503614446671638 59183431810618718 58478215351961230 146021361399568122) (.w4 300407899184108806 130395909531664931 199074227576315326 119845236515736974))))))) (.seq (.seq (.seq (.seq (.seq (.w4 44404101599789590 131100984092066790 118434369689029878 71707650898204562) (.w4 85781425560946878 209350718450503058 101972000647092018 195279306019505810)) (.seq (.w4 59322666055309082 19071374960952818 204427096718114826 285491817150615178) (.w4 303785603265795430 59746192812740226 146021361326556830 19109080557098246))) (.seq (.seq (.w4 129831138512146041 301674489329552266 116744729549016618 113507402263632226) (.w4 101973478205103098 195279306019505810 59322666055309082 193163493405688070)) (.seq (.w4 190776011401795250 122377038067867570 19214672339214778 206956295600802658) (.w4 118717850442208926 83957669801598894 24418755353579122 190210394199622322)))) (.seq (.seq (.seq (.w4 130362070472791330 241441236625987482 199112091920959922 121389977096230881) (.w4 207943635777946602 199041887386013314 17947987698588162 44404101599792470)) (.seq (.w4 212306502061196550 127580712981174198 129971652497054050 122233126505354510) (.w4 304915458855474994 59041182493778266 96481898558592506 47358935833446042))) (.seq (.seq (.w4 193163493405688218 190776011401795250 122377038067867570 19214672339214778) (.w4 206956295600802658 118717850442208926 118432474638426030 61613614542034590)) (.seq (.w4 131520254503753629 123641446317624938 62423555118270666 80048176796731382) (.seq (.w4 111115418971344017 212763911776832218 131100743573116957 71427262688991122) (.w4 283238157620547114 61575092847707114 113506710864334162 59041182456548178)))))) (.seq (.seq (.seq (.seq (.w4 209356319254973842 195279306159232818 59322666055309082 42291625994159426) (.w4 207943635702453618 189790385270756654 131241696051400086 59604149627585058)) (.seq (.w4 189366746800396026 79981056271781166 129972949666827818 270567913951009042) (.w4 47365142128561374 204427096718114826 303787909608443286 208930760924272438))) (.seq (.seq (.w4 130680579961067290 63126555470274482 59183607867050834 59604149627586190) (.w4 206956287010605750 189366746800398254 304916936243350830 232542228567887506)) (.seq (.w4 5985305472600974 110697398428442514 59041182486433390 300409947908937466) (.w4 233978924292183750 130821467792283062 130960238161366318 42291625994163882)))) (.seq (.seq (.seq (.w4 19219379679076294 263675684243087278 101123899145391366 232430150529912426) (.w4 232467138650901906 17106702378795161 292390372075050582 119985802076954626)) (.seq (.w4 97602893436882542 229753960569965150 195698357373049338 130960225353274806) (.w4 205130702706775746 19214672483391146 94085886725923290 59041182493771490))) (.seq (.seq (.w4 118718288658634490 8206667992993846 49891656565327010 190069854265868958) (.w4 235349823034299670 95356827446085582 288022501990140102 285349082365758906)) (.seq (.w4 58623269292676538 203721558298789502 235281519139295286 279856497746051185) (.seq (.w4 35404388273161530 269729304340535838 61157012391923094 125331060692812886) (.w4 192744034146656370 189790290692082990 204429909993264474 254122902))))))))
def a13 : List (Nat × Nat) := [(1767,1819898433569350829256219174045356538960887644383289536009873444413459),(117,21270183513564691984625206474263732243),(168,889390001556132077246290778681546686468703021093826421267659053352289224683339816),(2125,89728082579379463679645586552531779603),(652,194192037348706388730525808958499390511584764138378799072047906832),(135,37388452287644593681946661495777681424),(1414,889384575624016848241116096636263267405617421034466105128649760469059555289186323),(437,14684536119864157397011),(1511,84410744655738229560208822640937517075),(1651,197483648868940252630241728520304322255764457370624796667746172947),(2027,10603462675),(362,337593341768708786120287296019505734746131),(1938,58128385742419755460222536798766665321189719666582188679072665739849084567556)]
noncomputable def s14 := ReplayFast.carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s13,ReplayFast.get4 s13 0) p13).1 a13 = true := by
  simp only [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : ReplayFast.Good4 f s13) : ReplayFast.Good4 f s14 := ReplayFast.splice4 h ok13

def p14 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 146021361247002185 59293993952679174 197953593211030550 195138877895675578) (.w4 189366746721228446 79027009824263191 3984014983634370 47085230397390970)) (.seq (.w4 288020350375363846 189511353921510850 125335441537570062 142083413047444566) (.w4 58478215398361990 141799593079414258 204426993779021146 206956278420409362))) (.seq (.seq (.w4 121534404060974774 118717850442208926 121534404060974890 272860584563381918) (.w4 132508672648223225 272826280790532022 274903826108454558 259878593986005906)) (.seq (.w4 4012068798535634 211237261214918 190911384384110594 189649548908633654) (.w4 286612975410287962 70499744384199 189649548776120082 120830123942387483)))) (.seq (.seq (.seq (.w4 72763426412950 190919613541322462 45255651892069574 108728100241343470) (.w4 211319140559423638 39056394684798842 141797372688799482 142083413121502698)) (.seq (.w4 118718288572386998 146021013418218762 197669571339818246 108271030894139058) (.w4 143203626460711110 206956278420409362 189366746800393914 280146879626317102))) (.seq (.seq (.w4 269730575503787270 59746192973434262 39056394684794526 136730299034179322) (.w4 209210324580110242 204429918653978418 118718288572391378 189366746789778706)) (.seq (.w4 269975724872109370 98026501857024618 303361531002555006 136589557249282006) (.seq (.w4 121533167102267062 146018767227655670 291651587377927430 102530204738723566) (.w4 59181937122413750 90144163085878934 142784497868019130 252416853763100630)))))) (.seq (.seq (.seq (.seq (.w4 203725097269661366 93141779796398134 135323186078882485 59182474193739866) (.w4 203721562593756814 193447300725674038 63972572835845494 23014459977435086)) (.seq (.w4 50885323224056846 193311321928957966 122938570604615038 291686117826692078) (.w4 122380023165164062 102530608476790886 59746381775701830 58478245385406082))) (.seq (.seq (.w4 206956342873753230 143486252485774414 143063954155310574 208227498591981242) (.w4 195138877908391346 248480782582614614 189788126041806182 143522832764835162)) (.seq (.w4 93246825985280629 106752269081577102 142784497968416466 132508513669025726) (.seq (.w4 272824000009148182 189366746721228446 102812331459059630 79027009801489414) (.w4 102852709364861822 35396859414257769 192743725027887978 136591971067958546))))) (.seq (.seq (.seq (.w4 58478215397576170 59041182500064542 146021361257223930 39058421962970374) (.w4 303051774772846546 77344039575423638 59041182468344850 59604149627590210)) (.seq (.w4 248478007953921786 95390611747313310 24984557265948545 78461152106453398) (.w4 301817370025853842 45255651892069574 211320248720229358 39063429970990970))) (.seq (.seq (.w4 123360044412376354 142076257845713814 136589557174182002 59182474070005178) (.w4 59604149627586190 146021361257223930 9614111530226950 27522749820371854)) (.seq (.w4 69879923331892266 291827684252126366 96484325166221826 59744878537149282) (.seq (.w4 59041195338958482 57774605315282362 136589557249283834 132508681328204806) (.w4 272823385981390126 189366746800397206 79032922688167890 280146879676517314))))))) (.seq (.seq (.seq (.seq (.seq (.w4 35431742914102534 111542132590054565 143625358064951022 269732220576662510) (.w4 102530204749860246 59744878540557494 59041195338958482 125473786671990474)) (.seq (.w4 132649448740294446 195138487053782038 248480782582613190 189788126041806182) (.w4 119140062907274586 272863131457888174 233977880512240049 94511191342647898))) (.seq (.seq (.w4 141799335549930458 218217519533854186 203725840301627158 285351036654914862) (.w4 255089912527625803 286653893560047474 138564482958827173 230461324494835586)) (.seq (.w4 136587598809077722 206956278420408470 189366746800393910 138527907111439662) (.w4 89300674533203622 297133335591456106 128425550171802366 68752395763386726)))) (.seq (.seq (.seq (.w4 197244902299469950 230464008952552422 246789007770195210 77343068966422218) (.w4 102530286136003738 258328012881069730 142078826005597622 235948201021606698)) (.seq (.w4 92958895672199758 132510661090674314 118717850442208926 116047182947913082) (.w4 296432701879816146 70302251675484830 79028465585823394 61158141891908874))) (.seq (.seq (.w4 59182233658400686 92823574361343630 58901475757065858 59322666055304838) (.w4 146021361257223930 118715776066852102 142076236236129366 40890096830025635)) (.seq (.w4 280247894928721090 189649548736266354 230460031750807327 280278710340493698) (.seq (.w4 288026522013605658 123498337938378658 204425537638174010 136589557174177730) (.w4 107316039518855086 132510661090936466 118717850442208926 210902922871017430)))))) (.seq (.seq (.seq (.seq (.w4 114495730190452934 203723830198732434 230496444535214134 40606890723188469) (.w4 269020849339046578 201047421391539614 70307276817241674 210901566790633410)) (.seq (.w4 189510825783664290 204422269365325114 69456310658210930 102529062060756150) (.w4 92823574138521250 58901475757065858 146021361326556806 230466426886753658))) (.seq (.seq (.w4 252421393468426754 136589355430121410 69005065349959350 139685683141871434) (.w4 27233492384157250 31601461254620418 47498904467866794 42714542871217466)) (.seq (.w4 78465275198899446 192748500892190890 34979087795426578 59041182463497906) (.seq (.w4 58340145141585658 142780933077671930 61154791893831586 189366622291697582) (.w4 132508513669025070 298968643993669574 142785215078141114 252421603997716386))))) (.seq (.seq (.seq (.w4 235955519829381058 92958895672199758 59464533084931722 203721558298789526) (.w4 121393615107985462 280247821986635338 253399241538864666 285348893366624534)) (.seq (.w4 84943283239748578 210901566709761954 79026434264211106 61154074556697546) (.w4 59183607873996950 146021361326556814 230495572591056134 118289930043723521))) (.seq (.seq (.w4 68754182469785570 210901566790633410 189510825783664290 61154770394746170) (.w4 75513481756348202 59041182463494294 235948218202000226 92958895672199758)) (.seq (.w4 132510661090674314 118717850442208926 69878268776254842 2326431432509258) (.seq (.w4 205977408286956378 135179605278789006 214839441801681734 90149394568774894) (.w4 37226829015093210 6107 0 0))))))))
def a14 : List (Nat × Nat) := [(773,1089990970080591891),(1904,10953729299871017975122729245204625),(1953,149916136770209832244732049),(1990,502280369603528167639185663411182087856144),(1671,42041602307421872521228725886093197331),(1405,2497981583820368041754799673345691723461976080),(661,4178671602427408727119317984198675),(1019,304927232276668671766262846320212862722064),(730,27120218418912622192316411832784140846477345321595643500560403),(677,38884097560703010381620422476441714707),(2043,2497963888140367156116012710081738123723825168),(2054,1356855129508283597082806304906),(1938,554655168843421249023131148304),(2036,675200307089936818242126752748883122864240),(1961,345757127304743217094226737326564458291219),(305,272257632404965519596559674690877946077203),(1016,42041825436218291857402163357146480659),(1017,386150657783778852627704627442472363424277409043161120),(1000,37222562553590045414024357725704708112),(1991,193301654635131813740755529051419523047440),(1637,23295425664689111878859060915433375495914359472147),(1526,1899154613653997356354140937863302645494393547182149203086672764779267448877592466778440689372816787997089808)]
noncomputable def s15 := ReplayFast.carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s14,ReplayFast.get4 s14 0) p14).1 a14 = true := by
  simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : ReplayFast.Good4 f s14) : ReplayFast.Good4 f s15 := ReplayFast.splice4 h ok14

def p15 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 92964311771451297 58618961408494158 59041160978695826 34979504531375818) (.w4 141937925388834554 192744034146656370 146020936042616478 121394791863620870)) (.seq (.w4 303753241838294318 59181937336322914 203723830198732446 140848820486081838) (.w4 31036157495020601 78793351565002 25832319295494330 132226557622816158))) (.seq (.seq (.w4 267620440929799214 266775986127046306 127726673301014278 39056394888872998) (.w4 194716266059992782 192742402057901474 189790290692085406 208084081172485422)) (.seq (.w4 123503530695399198 260335407791015626 203867359444012941 242568540977827602) (.w4 34411696870198866 57077257340654910 285347123836290134 352803684549594)))) (.seq (.seq (.seq (.w4 190773400119608498 129027331066500454 138137566522317405 128854333910098302) (.w4 226664676497624354 190212511760325990 113506710917154506 44688289959742750)) (.seq (.w4 300267097233360174 111113984412943334 4014954890465290 353288985968770) (.w4 197951012025730226 85782628126106042 59181937122412290 206956278420801174))) (.seq (.seq (.w4 189506651065095526 189366746787419406 121393615109295418 61154207706060570) (.w4 129029036182151086 37374425568185901 45255656194512206 133068362575709782)) (.seq (.w4 119142227554934014 61154207724281418 120126847856123822 191896705729760830) (.seq (.w4 45249029060108058 59043686419859022 206958773773861974 203725458059628458) (.w4 119140062907272494 214844101881568102 24672189715777226 234968287024448226)))))) (.seq (.seq (.seq (.seq (.w4 18234509265932114 47499140908783714 211537900011562 9359320001085454) (.w4 37369687964319998 103938245190289358 227785529832704054 190212511817210154)) (.seq (.w4 208931190403962146 61154735939192406 59182040216575918 303785603302622862) (.w4 206956295600802658 118717850442208926 190773717880347494 189508901617734930))) (.seq (.seq (.w4 86773867953294219 74241041674079590 31601787526253034 47498908762833154) (.w4 78045639715652926 111119245802540374 96484819138842006 59744878510410594)) (.seq (.w4 59604136781219474 206958773794440846 132790207703617538 118718288572390630) (.w4 146021017713186058 121393615109297414 214841735435329098 280251468569052874)))) (.seq (.seq (.seq (.w4 302800637262136354 9226399465019722 193163493405689154 63123892693962134) (.w4 59181937109173222 140809658893799434 56227798555105018 189788126041806182)) (.seq (.w4 246789007835598902 204429909939260794 37226777475451787 285347123900518314) (.w4 69885369350654859 66078855744785766 139966157395266670 211868597688690))) (.seq (.seq (.w4 122091207858782210 206538563009192198 303787909600450934 85781618814421686) (.w4 59181937122411514 59041195338960890 140954910468408918 260297156670197750)) (.seq (.w4 118718288572384970 189790312167576842 119140062907274590 121393615109300142) (.seq (.w4 214841735435329098 125047906531056871 124485613539497634 45250944624036730) (.w4 118432484121185694 125614593020600238 59041182500063622 146021361249490682))))))) (.seq (.seq (.seq (.seq (.seq (.w4 300652348321502470 203862068044302754 103375484196425046 122654102050906146) (.w4 65796663447978962 126312954537640066 37366939177520578 193171297400329534)) (.seq (.w4 96484819138842006 59464206713949026 59604136702314146 39056394818225806) (.w4 125752779296539618 192747933960310246 189649548842833566 119140062907274514))) (.seq (.seq (.w4 121393615109300142 195279641165766218 260126007668578106 133352844256807426) (.w4 203721261826903970 260190297954786150 190212511605391605 90145614800520927)) (.seq (.w4 73961160108346978 203725595586402634 77337176409835210 120260971953953099) (.w4 23436135471711082 251436424401718694 90145614833196782 145456628895387374)))) (.seq (.seq (.seq (.w4 197953632041635130 145352991318676910 44690683090374233 90145614988778474) (.w4 118716025064328754 222826583142767462 227081825291277654 47359425670221410)) (.seq (.w4 193163493405688070 189790385182543254 135991552747050674 90150141755720414) (.w4 140570274653604330 25825782243984229 134763770993383362 122092831589994266))) (.seq (.seq (.w4 65802195472287658 63122629801609154 195279306029205894 34973744789264154) (.w4 96476473906106402 114493294759315098 78043226083630306 59180395385916758)) (.seq (.w4 42291626017490574 102536531067737458 203723830199256738 246786808812343350) (.seq (.w4 189790385182543226 111538910196111026 15696182531165270 114498655065542690) (.w4 145875332275047470 59322666055308794 78042603241412014 352125253388470)))))) (.seq (.seq (.seq (.seq (.w4 190773400119608498 303788107231728998 246785004805360482 206956278420409722) (.w4 118717850442208926 106617149551057227 58199390418831874 285353197099615866)) (.seq (.w4 145876208474197174 59322666055308794 102536531147560366 203723830199256738) (.w4 246786808812343350 73959883583884666 213960598076726630 135604669618259134))) (.seq (.seq (.w4 123642313851603126 251428594647240718 144469782822592238 47362616777314326) (.w4 122377141006958602 102530204749862394 59181937122413750 206956278420801174)) (.seq (.w4 189788126041806182 246789007835598902 260155113569982234 227825047980936570) (.seq (.w4 71706665620849 37367690804796254 282679313576693026 283095813727913602) (.w4 189790720191826058 204423068177075578 34977326929483170 301643691353115138))))) (.seq (.seq (.seq (.w4 236195944462746374 132226480253895042 106610780119440126 42010417313944946) (.w4 47078130816450566 85781824991598782 189790385063659670 194997736555484462)) (.seq (.w4 266769273095391746 133073078590049658 37365874254847103 189790385123822550) (.w4 262940233282162042 58901492973116682 69878170929924018 96342909199522558))) (.seq (.seq (.w4 266769273068652178 90150429499525290 261142479249149638 189649548842834250) (.w4 61156398187351354 204429909995363554 44685597852604747 135041702483132426)) (.seq (.w4 78464923018527922 251151942924568746 278593592808639654 96484819227975782) (.seq (.w4 59744878537149282 59041195338958482 141236385346554370 132367913634697146) (.w4 203723396542437706 212176174 0 0))))))))
def a15 : List (Nat × Nat) := [(1526,4543769842967534606377670016131088),(1000,599235824211135171095155556371),(1849,37222562533777866961405375595583528976),(1848,328066101102874851541339259938485227905040),(439,703197094000076111745608998924),(998,53172994204961934668263753765458542611),(1036,9261323991319606951955),(1031,745938497590435679343341774067083234066478),(1878,190835578535947128863254913026907258284549120127557648),(757,703199211796976256187407532051),(1727,27086184737440198422701375314674843667),(1618,2019419717810692338168656328652925721636706191516995108095529490893554463999381593311932452069392)]
noncomputable def s16 := ReplayFast.carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s15,ReplayFast.get4 s15 0) p15).1 a15 = true := by
  simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : ReplayFast.Good4 f s15) : ReplayFast.Good4 f s16 := ReplayFast.splice4 h ok15

def p16 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 189366746787420489 195279615432004910 260155113582040498 29878484647480698) (.w4 31596500319797982 120260185947571034 109564849840522566 144051521754304230)) (.seq (.w4 120121827943714214 145179620792146294 293657675327540630 102530608283722170) (.w4 59181937122413750 90144163085878934 144189961363330810 143908134278860710))) (.seq (.seq (.w4 203723396594342218 192464307265801518 190773301331824694 208088702440512358) (.w4 214842130560521646 260197139700063462 111537936531524873 294919845781250150)) (.seq (.w4 34982360563259102 123362372371289778 59041182505438494 59322666055308794) (.w4 303785603282834862 206956295600802658 118717850442208926 145488514719226726)))) (.seq (.seq (.seq (.w4 111537936531524873 144329045506727662 123362372371288102 59041182505438494) (.w4 59604149627593146 59322666055308794 189366746800396026 246789536050779566)) (.seq (.w4 57495573054590330 113896252509455978 111536218544606474 144469782995082990) (.w4 197951716351873046 114493075750592954 59181937122413854 140809658893797014))) (.seq (.seq (.w4 146018767163299578 208084081172485382 285347123985716654 118296422877859250) (.w4 282673167478495530 283095813727913602 121392300745235838 265685901772916426)) (.seq (.w4 265227315388026541 27380861154825950 78046434406892682 133075363377384790) (.seq (.w4 57778977442438526 132367660224152610 61158378068843774 189790290692085094) (.w4 190773370140691770 214841735435329098 233420010585955558 298012875164295450)))))) (.seq (.seq (.seq (.seq (.w4 213998255243990750 189647564473959670 74206330031590 31456273942381738) (.w4 193163493405688218 204426993779021102 30751899295193027 29942456867685222)) (.seq (.w4 124343943998933125 119140814459437906 285349116752498150 206956278420408470) (.w4 189366746800393674 352769315638574 190773400119608498 120266422416381286))) (.seq (.seq (.w4 123780749412308931 40606547143231310 126315694732156802 213995193167061026) (.w4 355187391398150 123641733997727142 113934661372677278 197955779373501538)) (.seq (.w4 109707816655986790 108721829427481442 59322657431160474 204422269190473374) (.w4 126456466738317826 260301924075900406 189788126041806182 285348893506605110)))) (.seq (.seq (.seq (.w4 272823325815936302 208227077765666586 120684463460161498 108301163101887566) (.w4 122797072837053854 23292769636615911 120121879438888662 208930670594169582)) (.seq (.w4 63124927625631546 59041182500063126 146021361256699642 128143615709353222) (.w4 80861728370565038 113084644294855906 28362763660233874 195417157292723562))) (.seq (.seq (.w4 113507402204778278 58620498997085842 128143491109815934 197951471510822830) (.w4 195275075477113526 59746192973436698 146021361326556830 111151458071024902)) (.seq (.w4 189649548842565745 111113628016214131 121954872702600146 57077257340650630) (.seq (.w4 137009012340360278 352803684549594 42573109589247154 102536531067737458) (.w4 203723830199256738 246786808812343350 192745812253674874 111151608474703122))))))) (.seq (.seq (.seq (.seq (.seq (.w4 246080445450360845 89583566845969126 285351126825765374 65801103450541862) (.w4 63967183717341918 109565249346799566 113653186330562366 57773875026528766)) (.seq (.w4 189934236442890050 209071893550927162 69457268492668726 63826252763040950) (.w4 109706656786483014 137574298894671598 59604149627593146 59322666055308794))) (.seq (.seq (.w4 146021361256699642 208083999520134406 234231361991154534 136304998376866190) (.w4 190353257761409522 7215531275392270 29910588427797518 137292763634670978)) (.seq (.w4 201615353622629798 189931040950132018 97469418843215114 59041182505437110) (.w4 206956295600802862 189366746800393894 58339887357693230 66078854840684326)))) (.seq (.seq (.seq (.w4 25970183454656570 128150689522320134 59041182478704558 146021361256699642) (.w4 251115024458126598 137432891252606914 285351135482682506 124627210022493030)) (.seq (.w4 257096405287505302 37234065965785365 294778854860201098 4014409422937838) (.w4 52285104354427114 9218445087146846 634089682699134 193163493445009418))) (.seq (.seq (.w4 96484819138842006 59322674610768738 206960715099080350 137012121896685014) (.w4 195279619739553446 203723396552136474 189366746787417390 246789007924989242)) (.seq (.w4 18619090430397818 31180863449662174 287034792548041242 89300674533199714) (.seq (.w4 122797751675587946 18968201351465158 62418989558602349 255651982116980790) (.w4 119563778607612442 208506297798958622 58478215531267794 106330919883441922)))))) (.seq (.seq (.seq (.seq (.w4 230605386277915274 59041182500065066 125332512394909434 207943682946436398) (.w4 247491135065529190 247458972204075498 76493090646459174 297311592858196606)) (.seq (.w4 106334209829968258 140670828428467046 285349425963404778 59041182500063382) (.w4 203723860331927290 119595303711215670 24703189562629157 14286541060905358))) (.seq (.seq (.w4 122511990056092362 214554956000330234 206538563004864610 199780599387988226) (.w4 189790290692871454 59041182504521082 206956261240015438 189366746800393910)) (.seq (.w4 139686310257036590 138564816871687482 33011915543970403 121532694739092070) (.seq (.w4 297879962127669014 295760585654996326 230176705633262082 189508910241749090) (.w4 189790290692871454 118152585543095646 132510661090936466 118717850442208926))))) (.seq (.seq (.seq (.w4 140671455433788854 295799279038697418 51730035709904397 295765722367198462) (.w4 352614680954402 21469478758981798 70641514513722 89724411710611422)) (.seq (.w4 246791893989788138 208508947810684282 203721558298791722 123500769013076022) (.w4 142216325183243862 133878201365237702 120120002747631630 59041182470836010))) (.seq (.seq (.w4 146021361257223930 249289079241774342 47085720023666094 21470268986827114) (.w4 140672902896878374 142641213336913554 58478215351965458 189366746800396026)) (.seq (.w4 199785937951853870 775028160433846 219624937284501994 135182023392956234) (.seq (.w4 76498012828410074 139684222891530682 106755726713625698 208506297815733806) (.w4 285349425963405214 219383958 0 0))))))))
def a16 : List (Nat × Nat) := [(1033,21925022523851850293750486277333607983922433753107),(212,239481477746467260741994571832305301661753869475250206),(28,9961448981879966531599),(639,31425853668966097246709016453294177466397021700115),(636,52178243624026988872874379207531413523),(968,3167046139608784118916447809024380682497163283),(1526,554659404363434525325858594832),(1695,33234574268184267528894929461720915987),(849,328066599380715208414318181956447386099728),(152,11802177398158002481939733274001776856945748257309949803479059),(2089,19259333158136028053523),(2101,389119629983798330006127522881534469555523260995039514903041294628548633548263720087244242963),(387,2676394351222105024357631685400844326580518931),(1816,96683437282496236902363222081931926566511596475822727992403296275),(1673,68140144256643542163779592139717187199880298020844599031974988366191615645995067808940051)]
noncomputable def s17 := ReplayFast.carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s16,ReplayFast.get4 s16 0) p16).1 a16 = true := by
  simp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : ReplayFast.Good4 f s16) : ReplayFast.Good4 f s17 := ReplayFast.splice4 h ok16

def p17 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 59041182478703141 72974172325743182 132510661091460770 118717850442208926) (.w4 135150362088378326 25828982094760030 24559432643317094 211116993348930)) (.seq (.w4 33004278943516094 192746233265062822 189790312167576842 59041182469133662) (.w4 146021361257223930 35819432506234118 201049629018755018 126981402843614562))) (.seq (.seq (.w4 73396427798020306 133919560700463138 189931041000718854 58619408137131274) (.w4 203721558298789502 200624912631795766 25969984753735250 189511143691455210)) (.seq (.w4 206956278420409498 189366746800393910 140667985179905326 7953903896403335) (.w4 295724689476223014 47358446165362210 265923525049909966 120542524242859374)))) (.seq (.seq (.seq (.w4 269167458140884350 142216325103032870 140671455433788742 146021361326558698) (.w4 208368197447652614 246789742292831534 269266041725848954 244250909662447130)) (.seq (.w4 189790286400132790 244286188535092574 27235308963172097 59041182478699878) (.w4 146021361257223930 45005074767222022 120119989848575745 206956278420408418))) (.seq (.seq (.w4 189366746800393910 47505603766619438 3448354303967246 127016723781977342) (.w4 69033870555024962 1341268998162262 269166573437651742 142639108967307650)) (.seq (.w4 121530525833956666 61435738529666850 59182233685528362 203721558298789518) (.seq (.w4 35821313767706678 140668861331738570 214842121920912970 139682960344385039) (.w4 132513053415905918 296611259855706751 135182023345379630 233415390248372350)))))) (.seq (.seq (.seq (.seq (.w4 48203554195312514 24982529839006138 70375187087762 297450118349522246) (.w4 106758458228283114 190212597655997846 192323569777579298 61436206600099118)) (.seq (.w4 59182474203696938 207943682949449358 118717850442208926 70300481052050670) (.w4 244254173914007382 142083202651849638 206956278420408246 189366746800393910))) (.seq (.seq (.w4 128388777833205038 66078357529371038 24981181421916034 47078130816450566) (.w4 32868506587701510 11617854574103326 35819355120933502 190208457232814026)) (.seq (.w4 121393615042581794 208508947810688586 61435738466488262 59182233685528362) (.seq (.w4 207943682949449358 189366746800396250 202171735374794030 94929847733788154) (.w4 108722585307126170 203723830198732434 202208209375793206 18227834829344477))))) (.seq (.seq (.seq (.w4 59182474065153366 203721558298789518 18264312095379510 133914114681931897) (.w4 493502509155154 219622287289286658 142500050703811078 119143245613702122)) (.seq (.w4 77339542784121702 102529062060756150 96477367241870382 132510661091198618) (.w4 118717850442208926 285349426039163394 634548244027122 297457797751571550))) (.seq (.seq (.w4 206538562842988502 142216325106573518 100418948967634546 125328608244994010) (.w4 132508681187036970 121533180087572262 272823325815936986 285348893509621086)) (.seq (.w4 275917652019027531 61152841790457486 136589557309966810 189506651065093814) (.seq (.w4 140780205202673718 195136575728191178 126313032095274971 261704656080407994) (.w4 125611942929826902 102533756687814134 59181937125821458 118718387232114334))))))) (.seq (.seq (.seq (.seq (.seq (.w4 122799843253491518 203725097359182018 261745252191375414 126425479675317705) (.w4 212868769243404314 206956278420408066 189366746800397622 208933509704650030)) (.seq (.w4 34416155146886415 34974457762612486 37231351632139583 113930770221047998) (.w4 126461539161410658 41306592422466878 193163493405688794 125895921806415150))) (.seq (.seq (.w4 261705192971898262 212874722008698358 63124257578748598 59322657431160474) (.w4 263115050284680862 189788126031579610 248475727481474362 209352792943040158)) (.seq (.w4 195279641165764010 116610158638503346 37228976365707595 59041182504518694) (.w4 146021361256699642 137398811744474374 123639595165092730 59183431752032534)))) (.seq (.seq (.seq (.w4 203721541118920334 122374869106233398 105632303752777122 79872362295398214) (.w4 59041182500064674 146021361256699642 238024715759195398 226660531838847418)) (.seq (.w4 92537056996429166 206956278420408066 118717850442208926 128141554072063479) (.w4 107877292966448123 201610289696018170 195136700272544934 59183607900081622))) (.seq (.seq (.w4 203721541118920334 89020084366020662 89055844191248302 57500264288951329) (.w4 278592574894179362 79872710265474886 41306734156906610 193163493405688794)) (.seq (.w4 96484819138842006 59322674610768738 204422269313156766 136871380102354682) (.seq (.w4 209212240125169462 195138877908391342 203723396583463782 189366746787417390) (.w4 195457513013316922 229760093895597597 94935521403406458 208508934911629722)))))) (.seq (.seq (.seq (.seq (.w4 58619567016838866 108722069897807486 203723830198732434 94966243249033270) (.w4 93241843983653369 141802277502126718 59182989447206970 207943682949449358)) (.seq (.w4 118717850442208926 113085262965803647 59041182504521686 146021361257223930) (.w4 198375539408835846 123357544774934739 47217433835282642 139686082550372306))) (.seq (.seq (.w4 74245169127036526 207801236063721194 121532918000328962 59041182470836010) (.w4 206956261240015438 146021361327476406 35821395306288390 88175495010420302)) (.seq (.w4 59183577877384334 203721558298789518 88210843807977526 52706483624150521) (.seq (.w4 44404247411490914 139683097588600242 66082321904897602 200905820560754510) (.w4 35824702571222602 208508947808454222 88736861274445882 59182233685528362))))) (.seq (.seq (.seq (.w4 207943682949449358 118717850442208926 206675507865226391 202037737758333930) (.w4 59041182505440814 206956295600802862 118717850442208926 122936702293809587)) (.seq (.w4 195842303422176234 76357150720466402 106898139214710910 94508683159735078) (.w4 114493294792478666 59181937139058614 78744783010858654 125333049187043802))) (.seq (.seq (.w4 218217519538966314 121533180087572262 118718288646968754 285348893506605110) (.w4 254666325789417035 122795870302968402 70868908262626662 59041182457595594)) (.seq (.w4 189366746800396026 237110389234142510 298863166932720809 59183225623219514) (.seq (.w4 96481516379375246 203723830198994586 233029719325610038 284783847483966045) (.w4 193590314415752586 7880231292770 0 0))))))))
def a17 : List (Nat × Nat) := [(1889,11500992994997504787740094548069819421643361709419317411708947),(319,340315601474924236614065145331819835793427),(1436,2698718240772953266902465191503609656041127955),(1753,510091749597716729095319085072),(1526,599235824211135169441256595472),(1869,60755643667067123573874704),(1359,58492806649413601815439600027091337230),(2130,1257823553364426094442722861180),(893,348491184639649917170596508187312684949520),(674,329433378371778138930759851096801372430352),(671,62568368241634918579896339),(2100,619041354125261202007807033363),(254,21468113688155244528531859074483504741041213653011),(626,5071206586986829697042553772769299),(805,2308389855281443866918399749473499782330974227),(1938,8264465629485964877840),(1684,2687546084784948213831415604932239070177943568),(1655,4908900262995403727457010895142931),(1834,835840631502063133326455595177161107219092158174748227398687940329491)]
noncomputable def s18 := ReplayFast.carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s17,ReplayFast.get4 s17 0) p17).1 a17 = true := by
  simp only [s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : ReplayFast.Good4 f s17) : ReplayFast.Good4 f s18 := ReplayFast.splice4 h ok17

def p18 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 190069665336859817 74352458547664162 215823320013802826 275782987787732906) (.w4 123641600904597458 101127597091528434 237783758410553206 95217258358314482)) (.seq (.w4 119140067245757878 141941460261604754 77339418173966302 59182392398252882) (.w4 58478215355893390 206956287010605750 189366746800393910 275502757128539438))) (.seq (.seq (.w4 89299248604057554 189505439951555946 69455816798837766 132510661090936466) (.w4 118717850442208926 47507910031021358 229191775028708554 299000339639239918)) (.seq (.w4 89299248604057554 252418923982558494 190773709287920902 43172605438002150) (.w4 84662281627439061 43419622018976110 74094819738794 119699503780273946)))) (.seq (.seq (.seq (.w4 198370853730978726 133917812782208514 78467521526435586 43144460717852842) (.w4 288020341566539014 189790286400129750 70865657051811130 113507144570308298)) (.seq (.w4 59183333000939446 141798841584780942 292244300334965038 58901475819330406) (.w4 58478215351961222 206956287010605750 146021361365225142 74347798485996806))) (.seq (.seq (.w4 215824406690466158 275923514657412982 99996736618694570 95216729958584282) (.w4 69456229090134610 58759707476953238 70863191822370446 125334264798321670)) (.seq (.w4 203721558238236458 189366746787155246 261990098671996218 70863191778723578) (.seq (.w4 208930756630613394 59183225616013110 146021361326556814 268143319951283462) (.w4 126315746328120550 125049070400642726 190210402824817142 195136356745680162)))))) (.seq (.seq (.seq (.seq (.w4 293934038076329398 80576019646841322 111958688553306482 56225462085552190) (.w4 105911550730639730 190353257763250210 59183431795542166 102536531028936334)) (.seq (.w4 105486567951238818 96483895730312698 203723830198994586 118718030871203894) (.w4 256916509674282926 123782471468654978 262131756187716838 189931041065208538))) (.seq (.seq (.w4 123892359524455690 124485991465296254 74242441815460218 229199093768978938) (.w4 56929695121477126 124913353632842726 101966928273282334 47358935833183890)) (.seq (.w4 42291625996780414 42573109562507310 195136356745680242 59746192973434262) (.w4 204426993779017374 197950496566349298 59464533284951834 203725097351841430)))) (.seq (.seq (.seq (.w4 118718030871203894 42616982899858438 220008131282800065 126279699715656414) (.w4 125189854927854942 42291625996780730 195136356745680242 59746192973434262)) (.seq (.w4 204426993779017374 197950264619765234 59464533284951834 101970269811967638) (.w4 203723830198732434 252416308346556470 125011374598725194 198795557059893146))) (.seq (.seq (.w4 71009753239067930 123928564871660730 42291625996782302 125473709486445938) (.w4 197951011944074738 102530204749864542 59744878510410578 59041195338958482)) (.seq (.w4 189788126031582970 146021361365224850 195279615383901446 105526640194690054) (.seq (.w4 256784066655096493 285349026527249670 125647453744469682 90149789500245929) (.w4 282252866279246618 266774856398997702 245377728862160822 62981879412098706))))))) (.seq (.seq (.seq (.seq (.seq (.w4 216110511585036978 189649548842833566 209350649794727990 132651042236602138) (.w4 124202699702867370 216146306032930482 283941247939710009 110550085352364218)) (.seq (.w4 266771575005187118 102112536289019554 189511027691424998 208931151754368270) (.w4 209212656808039854 263112774012700638 225500707101679534 223567395218982162))) (.seq (.seq (.w4 42862624749853882 70383894597282 25406791013433974 229200180327160458) (.w4 133212102262194918 89724184071315110 190212597582465514 70867701442614562)) (.seq (.w4 132650904718739146 263112774087415210 76178197587894190 79026464191093346) (.w4 262413059511748250 195279641165761242 194997736685115190 30862809338546142)))) (.seq (.seq (.seq (.w4 254524699148616050 300833676473597954 200343884207686374 132224676369991726) (.w4 123501177106930818 189790312167576934 189366746800397206 194716261716662078)) (.seq (.w4 190773455831238622 132792058884984506 216105452304010930 285353583669611446) (.w4 261562630096064179 61012563888379646 62841103229193506 262413059394837310))) (.seq (.seq (.w4 203720497352351002 208086331700483426 70867705742694194 209385237105673930) (.w4 79027340372025165 102248152964500898 61157377281689350 127719341749737791)) (.seq (.w4 92677758988553914 261984842566010794 227363794245848622 133351181964739558) (.seq (.w4 132367681658623806 70863191751461646 194995580548484798 189649548830512546) (.w4 208930756549479738 285353583669614390 226660141040965431 302800316118667046)))))) (.seq (.seq (.seq (.seq (.w4 42291625996785958 97888818121739834 273529349604056346 101967439286968762) (.w4 59181937122412290 70863127181198998 124629361878439214 209069565611151150)) (.seq (.w4 252418640531232174 189931457680186262 146020936109198638 248515546123277574) (.w4 39619258725107085 40041501258744682 48765550452605822 89724377495707614))) (.seq (.seq (.w4 119140161734774122 140670888558141358 238023500366548946 62841193473968210) (.w4 69033707342075430 142505122985478054 96901533992426146 267479256928816518)) (.seq (.w4 119138636933176534 70863200233131410 69457414453267078 101971528108149446) (.seq (.w4 102534095894419018 96481911317137058 208367948271388314 58624248663314378) (.w4 121533480766342782 59041182500069294 146021361257223930 207943463823938822))))) (.seq (.seq (.seq (.w4 25269372531346870 89729123290775562 190353257761409514 96901361238120214) (.w4 69037809183951682 122234144457432498 118152233235319574 206956278420408246)) (.seq (.w4 189366746800393910 55946916275096878 252665838447562698 69037809069000490) (.w4 119140780113468950 97713498568461714 108726747124406518 59746192899119010))) (.seq (.seq (.w4 59464533224392350 241301508519822998 236515707993397306 69455735116860102) (.w4 59041182457596754 146021361257223930 61434806438139142 285351603547606506)) (.seq (.w4 243833782636545795 199783700219629530 69461035147397814 58618987168991862) (.seq (.w4 58478245385537170 241296586389522062 136589557309966034 207946002242277046) (.w4 248514802941368098 0 0 0))))))))
def a18 : List (Nat × Nat) := [(676,37388716065444979434231227843913039891),(693,180358986903741644684067672841366051821611733882511379),(306,1471370839374194172545733292640858302620616691223471071251),(1793,557135284737545018517181587472),(1905,13252593258583149203708718184564423589286520541329997506211582748118900752),(695,145079400388508197552644253),(1487,347130055658808371523051613917811692429328),(561,631422266118115882766079123601),(1615,306287530936332345612766938057769860055056),(907,4138015174750466811775225497387027),(1900,4198931733947274037803435497627667),(1597,21925033691920296017725406893051219497728512426003),(1512,2942744668615005864638690948668960550961232348439389544590),(1765,37387762646097943897176422378656391184)]
noncomputable def s19 := ReplayFast.carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s18,ReplayFast.get4 s18 0) p18).1 a18 = true := by
  simp only [s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : ReplayFast.Good4 f s18) : ReplayFast.Good4 f s19 := ReplayFast.splice4 h ok18

def p19 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118718288624295497 248515928285974582 284783847483966045 51025755562640786) (.w4 57074860648370130 285347995811122538 40709850916394366 41589055473784846)) (.seq (.w4 31736318657102202 18085443739648898 22205674736651998 123075610097293997) (.w4 269729308635497874 215401893580180418 192323569780460922 59041182500065230))) (.seq (.seq (.w4 58759698918744158 118718288516290298 35542454426079286 292243136311264342) (.w4 89724377334353862 143032202522861486 141800838683624646 291542038868335646)) (.seq (.w4 298857849726241362 206956287010605750 189366746800393910 253301213277654990) (.w4 30758921557446473 73958514423306906 123081507014640246 291961450881025350)))) (.seq (.seq (.seq (.w4 135184269765449078 18508360810700550 139686185823838202 285348944953018870) (.w4 59041182469132238 58759698918744158 118718288516290298 35542454426079286)) (.seq (.w4 292243136311264342 83536110194495430 59745587229165582 203721558298789534) (.w4 83566506692251702 284783847483966045 83528573410156058 116042407850876574))) (.seq (.seq (.w4 190353253569863198 108721494368001966 132510661090936466 118717850442208926) (.w4 103799869928441430 193308848082196022 13307816592185791 31595568283713882)) (.seq (.w4 133912272102032246 248480743914277190 12214876432830250 284783847483966045) (.seq (.w4 190066349583965722 285349426163029282 74242420375060827 12175348847185302) (.w4 193308848036712402 185568007121831323 205693382059037762 171212637268808710)))))) (.seq (.seq (.seq (.seq (.w4 172338494227157986 173745808982348710 175012403429184382 176560477147566934) (.w4 178530759036179246 179797353483670286 181767626782216930 183598253515018934)) (.seq (.w4 185426749943780006 187115535380976242 187959913067647554 188663553265570334) (.w4 189085718486520294 189225639952712194 160090432858036910 156997480918880690))) (.seq (.seq (.w4 153478936332669266 151931210505195770 271135034322125606 248477840555578822) (.w4 103236645127000786 291539508921961490 175994022392040018 122802377142768994)) (.seq (.w4 181203684621882194 269729300037047862 192743694891027862 103798229326959890) (.w4 150523345994455018 96481516308993902 132510661091198618 149820856840162606)))) (.seq (.seq (.seq (.w4 147567781427220626 146301088195481686 202877549923734794 189649982660875526) (.w4 261419903956195775 128431537323180934 142498263950368574 57077759751427350)) (.seq (.w4 188800987924176703 188101814492796118 205693558139065562 185568058663179454) (.w4 182471748019360914 179093936625882154 175575396334638026 174167879715197690))) (.seq (.seq (.w4 172901289563460382 175716095165928266 179234639751484314 182753175747761142) (.w4 186271724629726306 188382864267089094 204427307300885746 170684596810486554)) (.seq (.w4 68752713410873633 271134136673963034 170649472590875638 203018966038287066) (.seq (.w4 22171254818673314 285348893507523206 69457101035737810 59745587175296066) (.w4 192604623703967390 100564819007971630 39058421907392146 184158235637914654))))))) (.seq (.seq (.seq (.seq (.seq (.w4 165160508595574138 161923456224793150 158545644831838686 155730796277600642) (.w4 58478215332961858 154041912091805882 151367809580601606 197953717815414974)) (.seq (.w4 59322666055308726 148834448888108314 146723322136170614 146161664966725698) (.w4 154887393540380294 212167534160186794 135186945460475138 193590314482206894))) (.seq (.seq (.w4 142362543032835570 189790385117926746 92966008215639730 132510661090674314) (.w4 189366746721228446 149854576767993430 19774572793889341 137712450563015302)) (.seq (.w4 28362866762258354 133920308065276066 120121832238812930 193731060628658622) (.w4 215401893580185074 190353249238453626 113509128897107218 58759698918744158)))) (.seq (.seq (.seq (.w4 100564819007968946 132510661090936466 118717850442208926 57073383038979510) (.w4 136593461374820466 245942636251159446 128422968926602390 298017526469821618)) (.seq (.w4 142083202717652326 296432908092511922 142078370736702110 41167345292452075) (.w4 37365865685778678 143068704326749762 189932316626197618 92966008349201694))) (.seq (.seq (.w4 248473120225298058 96484668762817622 132510661091198618 142361748485904030) (.w4 142083413047446830 113085902750128575 121952429087071334 41590026125516254)) (.seq (.w4 211125670183486 291961360599162642 197951012042382834 195558444679629702) (.seq (.w4 119140153142351206 118152585498009518 96477350061475766 132510661091198618) (.w4 118717850442208926 39058421885507250 274404298885631942 69742922595896897)))))) (.seq (.seq (.seq (.seq (.w4 192744562571412702 57070243647264018 43847223553920966 192741130866860310) (.w4 117623097538581778 42298416331818305 192749085075772750 213469407481500946)) (.seq (.w4 211180688016481893 211043532512624666 118430800525990642 47788918017949714) (.w4 43847224695659554 66359854034130866 299000124867546690 141800838645485522))) (.seq (.seq (.w4 288019834749525622 189790303580002750 69457569279053114 64248448047713346) (.w4 58759698918744158 59464533308539890 39062536563656342 59041182492463042)) (.seq (.w4 146021361257223930 57072820472452358 142645173374099570 65344456232734506) (.w4 65663197553563398 138558606418054234 28359478040137602 285351053745784234)))) (.seq (.seq (.seq (.w4 85783667649744170 60026486606202514 206956261240014662 189366746800393910) (.w4 193308848036711726 122795857553039699 57069925574548143 83811163979878342)) (.seq (.w4 266064390391303474 83813050545274906 234117363803033442 300126450090446558) (.w4 269727010828391798 105911400544410790 103799938719878550 192745958272735210))) (.seq (.seq (.w4 285348893509358866 65515132697644050 92966008137909890 35542454304441994) (.w4 59322666055311662 59183182848135118 203721558298789518 123500769013076022)) (.seq (.w4 136590085634072690 248475654417227530 300162214191498326 190066852095139741) (.seq (.w4 118438599094277410 83529651526240166 6404219338035042 42292910183743502) (.w4 192749085075772754 59182233530733842 39055737688229518 42332621504188354))))))))
def a19 : List (Nat × Nat) := [(1765,324284464085753872),(356,2765627275701421741173072189403312449621590035),(1799,23112492620517593456794767579647182413192400887825),(593,4989967991410765400194381911605267),(86,184097325136648333777787592228094041099405517079707667),(1926,1213257711839476452500421697711),(358,22656018642546212083569245422904840094259412729875),(1999,102033637146926034418857897306844268580073438979259565390451335185),(2106,304926234544298695138591583270875716386835),(835,2676262306043383646011501915505356956340822035),(1516,21923951961482158616318165622781566728292895293459),(1647,2497980222691062698992093606409113290097819667),(1707,1228112992716751905070507221161),(157,11249792449932428779510149200433340699886806516176170470498321),(595,1010234335658959001529345032328),(2132,2497980222691164130856521668429330800844210195),(346,93696437038099776064118803),(300,717040257167282680689991363826984007926702290906449652613502389051921691907874833)]
noncomputable def s20 := ReplayFast.carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s19,ReplayFast.get4 s19 0) p19).1 a19 = true := by
  simp only [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : ReplayFast.Good4 f s19) : ReplayFast.Good4 f s20 := ReplayFast.splice4 h ok19

def p20 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 291546415431091377 206956269830212178 146018767163297462 47647358977676550) (.w4 275917334237086314 189508910101367110 59041182463497490 92966008340287426)) (.seq (.w4 132510661090674314 189366746721228446 139682822657187491 207376704185107330) (.w4 65235440126860310 68893111776642882 119140075833070950 59041182463500206))) (.seq (.seq (.w4 58478215326533398 146021361257223930 268777045597033734 30751800530371453) (.w4 63969416879474026 133918864865041878 275776399101075106 256218419512287466)) (.seq (.w4 231873544297451454 118580042118405150 58478215321423658 58759698918744158) (.w4 96484668862039026 258328004290872986 59183182739735638 203721558298789518)))) (.seq (.seq (.seq (.w4 123500769013076022 253296630709159510 281546490282574065 28360732189986370) (.w4 190212511617582506 121387825442922414 8480974672958846 128424102758652442)) (.seq (.w4 300791458083837206 89724411710603898 231908904596212202 138558271419386149) (.w4 206956295600802094 189366746800393910 32025630942399790 103091157375320970))) (.seq (.seq (.w4 275497896279744322 196119904105464442 78605020694121478 59041182500064118) (.w4 58901475974123458 203721558298789510 123362187557932334 103516170158280058)) (.seq (.w4 78645990334073794 23292082487885981 78605973928477186 127022659263335718) (.seq (.w4 50458145586087870 136589351224544570 291539508921960374 206956269830212178) (.w4 146018767163297462 57070243612918770 122379477609813378 189790385183986950)))))) (.seq (.seq (.seq (.seq (.w4 121386343684183730 257304854037471346 229192569621119886 190353257825239782) (.w4 279865404492320178 50458004058604806 89299940204021666 269723656340311938)) (.seq (.w4 197953382781753198 192745958272735210 285348893509358866 58759698959372238) (.w4 59322666055305142 258331242674067122 59183182739735638 203721558298789518))) (.seq (.seq (.w4 123500769013076022 253261446337070678 254105188108109211 43419141016192206) (.w4 70375199802054 33426547242370482 241584993393378450 50458716993553442)) (.seq (.w4 292243136414944690 189790290692871454 203721558298794902 39058275999879222) (.w4 20872062648389570 119416409578079038 294636274776608610 271982689005274254)))) (.seq (.seq (.seq (.w4 142361778591698898 58620499047811222 285347965749626494 196543461054944698) (.w4 292810329812701058 103797215597759906 59183264344771522 203721558298789518)) (.seq (.w4 136589355430121526 135181027085950515 147286297859260470 133911748223897678) (.w4 149115906798722602 151789996273635482 154745560841130226 158123372234084678))) (.seq (.seq (.w4 161641903935132074 164738236056539666 168116043154264678 170227157021038226) (.w4 173042001280307966 175716095165928266 179234639751484314 182753175747761142)) (.seq (.w4 186271724629726306 188382864267089094 269025475126301938 196124164938863870) (.seq (.w4 116609944958080474 190210462944660418 146301088235458642 169524496055473418) (.w4 75511359921000234 291541076631161718 35538009013422674 298861934349196182))))))) (.seq (.seq (.seq (.seq (.seq (.w4 59183182848136126 142075686463145614 150524849260794706 59464533214566254) (.w4 184160902827542166 269729299998378886 192322122397584790 204426993779019130)) (.seq (.w4 127017415296094146 70023233525452354 58478215324964278 146021361257223930) (.w4 253265818407212294 255764137643805998 121953382394563818 68757635601604062))) (.seq (.seq (.w4 279856515032220830 288020651023074638 119136433642217602 248473120235261082) (.w4 100561271235746990 88738755296822930 211040032320330782 59464533212337658)) (.seq (.w4 269727852654298774 118716415987748246 192323556839462558 204426993779019130) (.w4 237186789136863170 116603815943801274 119142816085641410 66501287243613834)))) (.seq (.seq (.seq (.w4 132510661090936466 118717850442208926 285347965729968066 92256084586956643) (.w4 59182937872081126 59604149607270030 189366746800396026 164700591702347054)) (.seq (.w4 163471680266244710 161782834699899550 83391190450242366 158967865887101418) (.w4 155449334186054026 152493739553001770 149397428907479254 151930626385973386))) (.seq (.seq (.w4 146863832104374362 920778847755802 78886594310774906 149683108649179142) (.w4 207521199761589830 270429220893691418 203441174112962514 171353091288273598)) (.seq (.w4 173886456275866390 176701283355005794 179938352964637618 183879110015783954) (.seq (.w4 142640612158018698 147006115707557142 189507492825339150 248475654390222906) (.w4 63827601471902418 58478215368345258 185704934859147510 291543404599252150)))))) (.seq (.seq (.seq (.seq (.w4 175994022392040018 258329086845719906 123498947825699626 253259818404611158) (.w4 181204827111759790 197953717815416374 59322666055308726 193449478233724666)) (.seq (.w4 142362543032835570 189366334483533102 189790385117926746 269835391058646706) (.w4 226520670568254754 211383519616898 128424102958007442 59182418280518934))) (.seq (.seq (.w4 203721558298789518 39058275999879222 66929004979652154 59041182484990530) (.w4 32025630937156974 137712227233104454 189927282904598870 203721558298793250)) (.seq (.w4 193590327365799990 192323556830027250 204426993779019130 120403739922632114) (.w4 7959298108099942 41306459275068906 190067092796540050 15101726821913878)))) (.seq (.seq (.seq (.w4 103090740888276298 91977933803031910 117027308501271050 127023213382801414) (.w4 139683527107741550 269866270907893578 119136691318361026 110411993537251910)) (.seq (.w4 92966008137909890 298857141056505482 258325470260300470 59041182492460118) (.w4 120967640211199738 193731258282871258 215402460653098362 132510562362265550))) (.seq (.seq (.w4 192743694891029766 123360740208350482 241546627618375226 128422977486521502) (.w4 280569093011211598 211037575513710586 121392657267891698 118718288569242982)) (.seq (.w4 118580042164671762 136590076931677078 142078826005599922 197249960636816414) (.seq (.w4 116609756040206198 246474290823760066 2049788182463710 56789713417208870) (.w4 189931122761473830 229610782 0 0))))))))
def a20 : List (Nat × Nat) := [(60,33233864264995618972541522722410463251),(471,316951038063858446436321943571),(1799,37222805957362990066138143948454232083),(475,96683688415607758928857334048088161256780209634808485575903371283),(1499,37222805957364501518560567414275440659),(1807,27120120328740231820668104398084440195235608169114339137306758),(1751,808883153744677408969208224028198108418618748861314944154725513322513)]
noncomputable def s21 := ReplayFast.carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s20,ReplayFast.get4 s20 0) p20).1 a20 = true := by
  simp only [s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : ReplayFast.Good4 f s20) : ReplayFast.Good4 f s21 := ReplayFast.splice4 h ok20

def p21 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118580042162314077 141797351028884466 120682458567580511 246643799132276054) (.w4 54396656353616074 34129693522068686 212431280997866 45670661491326978)) (.seq (.w4 298012883613713334 142639156027267794 95920417531698238 253260802016350142) (.w4 58621332298337578 59183049564817022 59604149627586190 206956269830212178))) (.seq (.seq (.w4 189366746800393910 123504728829660462 253296630569174102 192748221649985281) (.w4 204427071085679878 135178909730643715 139684506511675102 123075305107817262)) (.seq (.w4 136593315324043182 59041182456547478 58759698918744158 118718288516290298) (.w4 292243136355438646 135149614750438782 108445431068302986 248478476127505634)))) (.seq (.seq (.seq (.w4 59041182500065066 211323783548047298 122802377142770278 58901475922348946) (.w4 58478215351961222 146021361257223930 281094390105445638 133915922812437246)) (.seq (.w4 138558606605617462 40750115237856618 21322990088029206 32580730702069774) (.w4 211041689941902234 192321697062128946 72132131158302638 59745587155109522))) (.seq (.seq (.w4 248473120442091166 237782439896876118 92964840072088954 58619996485650058) (.w4 203721558298789502 57072674509361206 135149614702731378 108445431068302986)) (.seq (.w4 193590314417851618 141935558800247826 237782435666400754 92964311668428194) (.seq (.w4 58619996485650058 203721558298789502 27975198791897142 41307627541043921) (.w4 27942217591881738 192324218251839422 136593315479360866 57072756069565526)))))) (.seq (.seq (.seq (.seq (.w4 142640436025172082 58901475938474546 58478215351961222 146021361257223930) (.w4 96728280359965958 234123140574285190 83536111091910966 123075305108082530)) (.seq (.w4 248475654467032342 65515132692401962 82685059022260934 132510661091460770) (.w4 118717850442208926 96795834848577110 235808047849869057 96761372006747146))) (.seq (.seq (.w4 59183431842864022 197674699551999630 211323783560893930 142083413047450214) (.w4 253264310905146786 92818166774041170 132510661090412162 118717850442208926)) (.seq (.w4 234123140574251711 83536111091910966 216673779356864354 41307576004185478) (.w4 70379482055262 190911384384242590 192323574006614718 63828619345338286)))) (.seq (.seq (.seq (.w4 59745587161138858 248473120442091166 211464100077700182 253264310921140838) (.w4 92818166774041170 132510661090412162 118717850442208926 65552821243151958)) (.seq (.w4 133915394515468497 142500248384113722 493841789688654 190911392974307338) (.w4 190069854466671386 59183431894766870 291541076620281486 197388663320019954))) (.seq (.seq (.w4 121393340250527602 58901475922348946 58478215351961222 146021361257223930) (.w4 113048241256731910 111396369957854530 28644341764398746 285349013600666406)) (.seq (.w4 59183577871749070 58478215367296654 206956295600802094 189366746800393910) (.seq (.w4 12213330248011054 235808047849869057 12178141505195018 59183431842864022) (.w4 197674699551999630 211323783549884282 122796450306923110 58901475922348946))))))) (.seq (.seq (.seq (.seq (.seq (.w4 58478215351961222 146021361257223930 12213330174743814 41307627541043921) (.w4 12179618896085002 211036716400839990 136593315392984410 57072756069565526)) (.seq (.w4 142640436025172082 58901475938474546 58478215351961222 146021361257223930) (.w4 135149614680970502 281412405680605254 40750115095643538 636932951311386))) (.seq (.seq (.w4 193311850210205458 136591601698149758 291539508921960598 235953655759045618) (.w4 58759698918743070 206956261240015438 189366746800393910 39063215089061166)) (.seq (.w4 292241959468470214 141942546699066262 49334410331857003 40750102139574286) (.w4 36804118124365122 269583648935051274 192748900390084082 35542454428833042)))) (.seq (.seq (.seq (.w4 235950103673376182 58759698918743070 206956261240015438 189366746800393910) (.w4 18511315541364014 288020650982580338 37795387132972994 211125595604126)) (.seq (.w4 192605121931052366 41448343744321539 272124160745342026 118855001607706626) (.w4 288027831978631274 192322130878207854 59182315134588258 39062235816461966))) (.seq (.seq (.w4 253264310921138114 92818166774041170 132510661090412162 118717850442208926) (.w4 72167483195852374 493012903075965 31315055379283974 22874043682095990)) (.seq (.w4 275636890060523750 296605130846834530 135178896856253294 77342832726449794) (.seq (.w4 82685076202653410 92966008138958498 132510661090674314 189366746721228446) (.w4 66361988597749626 82586429465895026 117868580764852241 28648765566289282)))))) (.seq (.seq (.seq (.seq (.w4 31456497292870790 353340568044694 32441384830566402 82548363294737298) (.w4 189790385119240002 108723315506746714 35542454304704146 141934948974795670)) (.seq (.w4 123363665087502194 66361988522511670 253264310921136130 92818166774041170) (.w4 132510661090412162 118717850442208926 82586639924397654 110130449820883949))) (.seq (.seq (.w4 493846306164690 18509108115086334 288027832046133354 72131727328872746) (.w4 189790385277044310 118153465944154030 109285621142849170 248473120442092610)) (.seq (.w4 142078826005597622 237782431360685546 92964840072088954 58619996485650058) (.w4 203721558298789502 72166770135470134 122795866027794449 91412359631374635)))) (.seq (.seq (.seq (.w4 41595725550783018 47788917839695142 92966008186279178 197666886929024650) (.w4 136588440647178098 127024372933396046 39063215101516798 248475654333468614)) (.seq (.w4 253263134054227886 206956261240015558 189366746800393910 918879522622766) (.w4 110130759061143762 8099898283592938 32580739292136598 279864800091636634))) (.seq (.seq (.w4 45249252255669246 82551326832264782 285351126890124570 59183431842860330) (.w4 291541076620281486 141934949091181554 211323783547785158 253264310921140838)) (.seq (.w4 92818166774041170 132510661090412162 118717850442208926 53974361264195586) (.seq (.w4 277465502382621650 211117002130922 41026234171981826 128424072896906282) (.w4 285347407336771098 258442326 0 0))))))))
def a21 : List (Nat × Nat) := [(1751,326705304003099180004578521050826940768273),(1799,4543799555342161580543664806166547),(1984,21270224046194738257369629835198423059),(1536,4114786958881953586999474857604217005414703121),(2079,436943829350593080942704066375240506376211),(512,4543769842967534854089944112300051),(586,1228112992421590485791657173167),(1988,61315509638543525697419990775047127059),(784,5132004289128531447401433882951699),(1971,466929796782742252615941484429807189756028594758228648418090719761185663480913934)]
noncomputable def s22 := ReplayFast.carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s21,ReplayFast.get4 s21 0) p21).1 a21 = true := by
  simp only [s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : ReplayFast.Good4 f s21) : ReplayFast.Good4 f s22 := ReplayFast.splice4 h ok21

def p22 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 142639156251004865 193449585604628422 274794207875274102 280991056327806722) (.w4 241577155040051458 77342832726443050 206956278420408034 189366746800393910)) (.seq (.w4 56088220620492078 86063639225737011 128425953925203846 74663322959290162) (.w4 141941528881988594 110412912677164390 189510825693879370 119703266393524698))) (.seq (.seq (.w4 248475654259022242 78892177752524950 211321086321168170 92964840072092262) (.w4 58619996485650058 59041182500062846 146021361257223930 197703188048450822)) (.seq (.w4 127019811713523353 55804082956337754 70379532649622 32159506121688498) (.w4 142502739419143666 122795866188221694 285351126889993574 59041182500065066)))) (.seq (.seq (.seq (.w4 291539526102354222 123504728829662898 211183054597719126 235950103858452342) (.w4 58759698918743070 206956261240015438 189366746800393910 142639156059770158)) (.seq (.w4 41278526013508674 37507530861641738 70025204895651122 288027832197121286) (.w4 110412912616348262 253264310921136130 118580042164667478 58478215351966614))) (.seq (.seq (.w4 206956269830212178 189366746800393910 39094168997530926 266912565858342853) (.w4 139682023788713730 235809048446962818 292243170645182638 286618331157831406)) (.seq (.w4 257627735721053374 68333855359175626 102530754324006594 90151258371851938) (.seq (.w4 96197000576831450 141934841540576914 298863875620933574 58901475815660082) (.w4 58478215351961222 206956287010605750 189366746800393910 245623878705418190)))))) (.seq (.seq (.seq (.seq (.w4 37372733365617886 227116902274110822 132508694047695153 296465647496367291) (.w4 58344397230774582 47639924628361158 37365865443433838 190212511750098498)) (.seq (.w4 222830719196271890 42011590005425374 7670440076050446 245698292301239654) (.w4 127016302681718985 296569290483242266 222823567991308994 42011590005425374))) (.seq (.seq (.w4 31174317890928654 69174479258977130 245657502885027486 291684893743848814) (.w4 299000520086853330 192748908856541710 69457569124259090 204423003630013622)) (.seq (.w4 90146697193260018 114639474093662126 58619996650676526 59322666055304830) (.w4 291541411775975374 206956269830212178 146018767163297462 211382391772422)))) (.seq (.seq (.seq (.w4 245516610751235806 70441249786367554 35539834585423654 87471794673520582) (.w4 37366350858882818 99153024557063534 132510661090936466 118717850442208926)) (.seq (.w4 99188449460555718 70025209141594677 200768158297033146 211326244653700542) (.w4 122096044219632810 57917168089760450 58203741192263870 121393902914183470))) (.seq (.seq (.w4 92539243085892182 59041182505437110 102529044880362062 59464533085718178) (.w4 58901475974121110 203721558298789510 35541994824207662 90146697292484546)) (.seq (.w4 285349425942564826 280841681644324471 189363435216510098 50737124258844082) (.seq (.w4 127015800365580514 245236122734006214 33566945430279482 139689595841478658) (.w4 122374654369537522 189790290691954022 141939995625723226 31848019059478490))))))) (.seq (.seq (.seq (.seq (.seq (.w4 138563910862700566 199499652746248934 118436757782207474 128430463644540658) (.w4 115197394595420350 195563242063465630 69458294973730750 96477350061477046)) (.seq (.w4 92966008138696346 132510661090674314 189366746721228446 142082077391651826) (.w4 58198716239514114 39059010361822626 74809758803398442 207805019986139554))) (.seq (.seq (.w4 118293984351557834 9078605274749134 33426499956835274 256219970139784338) (.w4 201891631489682086 68332395066367918 96197391210842262 58619996485912210)) (.seq (.w4 59604149627586174 146021361257223930 141934841596155142 122795234691324822) (.w4 136586924435246026 281546142301329003 290419158063292227 275784160092291586)))) (.seq (.seq (.seq (.w4 8374853373857074 774109875994818 141799820860923026 118580042162050310) (.w4 2047257572511154 41834273287507522 36521633816576022 8413400817008842)) (.seq (.w4 198236949403731853 258048552372868618 118995550014474174 256219798167945266) (.w4 142503508153533474 113789727628660142 292247555814135522 68332395066363194))) (.seq (.seq (.w4 59183607914104514 58478215351961230 291539517512157878 206956269830212178) (.w4 146018767163297462 248476367198950662 123365116673593286 39059010361820790)) (.seq (.w4 95915893815873322 278596229965485938 78886894939740010 189366746882182446) (.seq (.w4 115795009211533826 115765502725658217 136590076918701998 59183607898901522) (.w4 58759698918737550 206956287010605750 189366746800393910 248476367198948654)))))) (.seq (.seq (.seq (.seq (.w4 58196143421329350 269731035162381531 189368172653775974 201926871840789778) (.w4 32447414917203265 26114442922237426 201894500727590786 278598763919904174)) (.seq (.w4 192744317664302522 114494291315594514 59746192745498258 59322666055304862) (.w4 146021361257223930 90148599842149638 258014683265044442 30757590229124938))) (.seq (.seq (.w4 117447562445655202 118152757278736586 142076296288603318 58759698918744158) (.w4 118718288516290298 142780933039394870 229863260151160750 139686044125825186)) (.seq (.w4 123217245161462762 123079282496182286 74494099395954 5701305055117374) (.seq (.w4 205975604231078046 257908819926781326 190770801486136558 41448669986888690) (.w4 492828199289878 192748908819455134 142359588160476434 59041182505437282))))) (.seq (.seq (.seq (.w4 291539526102354786 206956269830212178 146018767163297462 141934841675977990) (.w4 123365116722612738 8131925990245986 53270125251335473 245517693082992646)) (.seq (.w4 70441249786367554 285351126889602854 190877369401675718 189363916257302910) (.w4 52959488421467482 358391448405382 190918634289038554 41167156343283254))) (.seq (.seq (.w4 189368172753649670 123362647162557714 21041746189977186 49048567368975766) (.w4 47078139406385166 192745898210171658 120127234341049694 47359485577465162)) (.seq (.w4 70379668309202 32159506193122522 40467935807479282 70445398797917750) (.seq (.w4 113790019686698962 195703979717631938 189790385136932278 114492306994173274) (.w4 59746192745498258 59322666055304862 278631259660031738 0))))))))
def a22 : List (Nat × Nat) := [(277,554659404658830142779307589651),(1613,2676243247572319234658905265708454815006433299),(814,42374274424411146780174885501966811155),(2124,1471363354201411795623919614601917643656933522531080732691),(1883,18270510099005121042703880659981531554639866126353),(1745,46694001410057744538755997298325848083),(50,5679569910981827565125686995976211),(218,435594664253235434444182966973491690340371),(413,554659404658816631980425478163),(1747,304926234544298695138591596781674598498323),(2000,4888568330348907482230793481723923),(12,33233864260030257735851053988467335185),(59,304926234544298695138517809805379760291859),(822,596754806382411029614476656659),(1434,4237488717444372983347818721334548678954197011),(1788,2329577319441098164871054544394015666355631362791924981777),(57,2676394351056113786651733677060545197962846225),(1631,1282544570938117141093646139411),(1933,167628119124258414115527163938830006423634357055127571),(1375,2765627263737051288782836823565698713919291411),(1979,2127893921829727394901209721863693974531306270310821036461285101118833726974472126403833279700996)]
noncomputable def s23 := ReplayFast.carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s22,ReplayFast.get4 s22 0) p22).1 a22 = true := by
  simp only [s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : ReplayFast.Good4 f s22) : ReplayFast.Good4 f s23 := ReplayFast.splice4 h ok22

def p23 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 118717850442211053 285349614968706738 67879156853180002 208649367543158274) (.w4 119136910326439078 112068593530899766 90989085207399854 17948116495044354)) (.seq (.w4 59182418146827482 58478215334004366 146021361257223930 135145418497922310) (.w4 73508651962146538 75795635258988902 201051810800535666 211326244574664266))) (.seq (.seq (.w4 208646747694632106 70025432523019998 1760573905246770 8100907581244450) (.w4 123359941422286434 39059010346878582 192744322048656370 248475654467032338)) (.seq (.w4 69456035837185998 59041182505438334 102529044880362062 58901475758114466) (.w4 59322666055304838 146021361257223930 35575736061859078 195563551288400377)))) (.seq (.seq (.seq (.w4 94228092945375662 132510661090936466 118717850442208926 53410153051426174) (.w4 2048899173778578 305725215722114626 297314943076601190 55240712084983178)) (.seq (.w4 139681967953609878 120825858993365158 192464307265803622 59041182504525742) (.w4 146021361257223930 121531157074875654 41345406171026734 74051707667313))) (.seq (.seq (.w4 233976948683906086 69033690162204514 296465647633631142 119137825191432146) (.w4 59182233525489614 203721558298789518 121530444176101430 142646152551538702)) (.seq (.w4 287073627773273686 287043249402093717 288726661893653654 57073404743190226) (.seq (.w4 229297814681882526 24284344290186646 139681967953610274 120825858993365158) (.w4 190353257825375590 123500854915306770 275218323975607703 175999369822143278)))))) (.seq (.seq (.seq (.seq (.w4 63967196415856482 296465647440955306 119140161663602642 59182233491804110) (.w4 203721558298789518 121530444176101430 268882216544835362 57072811953036182)) (.seq (.w4 61440724970180550 194472732708373490 17669965756701349 88035561847194406) (.w4 194437982113171874 121530864945008046 123501499014647162 288727250431182422))) (.seq (.seq (.w4 285346342246876882 133877797676060614 89728887116340510 41596902146770058) (.w4 633329439408314 55381896083865614 206538571347330566 103379959728377730)) (.seq (.w4 210057842004137406 189649548770741022 103233307925744954 132510661090936466) (.w4 118717850442208926 106333535640554878 136587607470965758 142645027478635506)))) (.seq (.seq (.seq (.w4 142078787367669174 116041214061347991 17666903576219394 5703955053223422) (.w4 41869521141564546 492604835561658 8937116134866946 128424098439956190)) (.seq (.w4 118574969805804810 206956278420409362 189366746800393910 35961673235762478) (.w4 35540384132702222 121851063440711598 233982416001507581 142504216822488102))) (.seq (.seq (.w4 113509128826063794 58619996485912210 203721558298789502 142641067429400630) (.w4 299561825149295443 246079509155973011 89724411710611622 142639525472307690)) (.seq (.w4 285347132662549882 17669402269421238 120685082878217986 233984477730375806) (.seq (.w4 142363552413455646 59041182504519830 189366746800396026 105345254994939182) (.w4 61440724905559954 246083851462057902 140671382392606506 293790621734439859))))))) (.seq (.seq (.seq (.seq (.seq (.w4 69739301747753630 65801117389621154 139682822726686186 69457586370057498) (.w4 58619996485912210 58759698891998846 189366746800396026 122093016190094638)) (.seq (.w4 121388164726198226 132513053389955086 142638705134476114 35540508761851478) (.w4 98314203464044330 65663214729371106 246082713284577698 85783667550920622))) (.seq (.seq (.w4 206956278420409498 189366746800393910 35542578997824814 142076236142415238) (.w4 75337251597258710 135184484523378862 120683184502677762 55240213673875854)) (.seq (.w4 139690931527156430 190210402824817142 59041182469133602 146021361257223930) (.w4 288726666175780102 76456382619649746 65798441811383918 69743841532773226)))) (.seq (.seq (.seq (.w4 77339594321625290 206956278420408246 189366746800393910 208508947829820718) (.w4 136594440528135890 17666679287811998 299563426980763714 31181769791835362)) (.seq (.w4 28366212438229210 121530865137947914 61440724905561038 57072811794566582) (.w4 136586817059098566 111261197618749358 246080239401241694 142357230158024070))) (.seq (.seq (.w4 146021361257223930 208508947808064774 140668861353231346 3878283566092230) (.w4 70383780561082 3448130750054666 119140071537708610 285347132506839958)) (.seq (.w4 2188755175968554 137715757698187754 87893248094703490 18088484611361186) (.seq (.w4 286339562021522790 239893845795473910 142359738358367382 109706673966876822) (.w4 132510661091460770 118717850442208926 121392446894574974 136587607470965758)))))) (.seq (.seq (.seq (.seq (.w4 248476371726566386 113893555267375006 100418949141564606 285349610642935770) (.w4 59041182505439182 96477367241870178 132510661091198618 118717850442208926)) (.seq (.w4 35539460851701538 6973855489560362 5982582545653986 286330538361035414) (.w4 32721511145866406 778142851334750 9644235246600206 2041533255581962))) (.seq (.seq (.w4 189649548851878094 77338868472157534 132510661090936466 118717850442208926) (.w4 57780321768115582 288724699004866462 285346342246876882 78186646588460998)) (.seq (.w4 133919723843686146 139682831347556298 3877275474532846 24981902814019770) (.seq (.w4 41447192468586618 190212498723767438 119140157437187362 206956278420408470) (.w4 189366746800393910 35961673235762478 288724093433617302 267475365585422034))))) (.seq (.seq (.seq (.w4 35540384128634782 775070910226350 229198552510568118 190353257825370918) (.w4 351982264620382 7388887797268590 18085478071606678 127017539864956638)) (.seq (.w4 65656145063249854 41028703770709890 189931041137950762 118574969805804810) (.w4 59041182463494294 206956269830211362 189366746800393910 35964787087052078))) (.seq (.seq (.w4 35540384132702222 140674702508236718 72833867560617558 202035233879165054) (.w4 195838167323058434 8376008973027238 113789727628660690 69456310720466234)) (.seq (.w4 72974189506137270 132510661091460770 118717850442208926 35961673316765054) (.seq (.w4 37229358543608726 142076369516824150 90142406421842726 285349425966026714) (.w4 63967316677920795 59605230 0 0))))))))
def a23 : List (Nat × Nat) := [(1482,407111698871971931667915405413305384516701817056501906),(796,152938414470800303296561338),(1978,4056959818784137609539587064078349),(252,67707446857737113098780691),(2051,596749668226132129456167911443),(1910,272251816058774785074202701623767702069265),(484,348491185633606835132267677635855954968595),(865,281787033674685662494921646079261098115091),(405,4888615372071027511476144870522899),(10,40047537128005859809361113172274315283),(236,38388006810103261400883219),(456,4888615372071027524986943752634387),(518,4990069517304471938362956759433235),(454,1395269399429614417583413434336710083213214559300345508563921922146323)]
noncomputable def s24 := ReplayFast.carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s23,ReplayFast.get4 s23 0) p23).1 a23 = true := by
  simp only [s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : ReplayFast.Good4 f s23) : ReplayFast.Good4 f s24 := ReplayFast.splice4 h ok23

def p24 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 119138632606747689 59182233552363438 59604149634270862 146021361257223930) (.w4 122973132214965510 24567666099421901 190210978291581726 269126120156239138)) (.seq (.w4 123216528005074026 72976139468086250 142781246479597610 57070814646830882) (.w4 59183607941894046 203721558298789518 208365474491338806 288724054824130342))) (.seq (.seq (.w4 285346342246876882 295585652832669638 229760291355563630 142360322529369114) (.w4 92818175364238354 132510661090412162 118717850442208926 286339457852476834)) (.seq (.w4 270152221124919494 40610769067644658 37084446483743882 21322728071824550) (.w4 70383777284218 2040966320292114 189649548851878094 118574969808426330)))) (.seq (.seq (.seq (.w4 119423341667749246 248897806571473018 59041182470834650 146021361257223930) (.w4 57071458967819526 61440724891536762 142083202573995818 23159449360041127)) (.seq (.w4 135182706347934190 917050788612522 127023797567294018 68897805986892054) (.w4 118574969805675434 121528940847370190 248897939874977570 288725364755341034))) (.seq (.seq (.w4 88736861427928798 59041182470840238 146021361257223930 271238428003603718) (.w4 209636703238166106 142364707646540574 208365169426761346 248896655584597798)) (.seq (.w4 77343957954660826 132510661090936466 118717850442208926 230176172993972135) (.seq (.w4 51440443476484262 65661178830984638 132507968281184078 138559826232807374) (.w4 268600552613249855 278451223124712362 56085166973192134 68332395066363194)))))) (.seq (.seq (.seq (.seq (.w4 142075591923533506 248897806607915926 59041182470834650 146021361257223930) (.w4 57071458967819526 285347132662549882 116637278080928718 290561398972815745)) (.seq (.w4 248897806669777702 142359214372358618 59183607910566038 203721558298789518) (.w4 61435536648376374 57108404431684594 119698099306174697 135185588238749570))) (.seq (.seq (.w4 122374091640212358 141802277574876674 103235292245333278 132510661090936466) (.w4 118717850442208926 214244873431092606 266914988423841862 2189520766306758)) (.seq (.w4 3870454986118466 70388075528382 121393533371090254 189649548911778382) (.w4 75509281123538194 92818175364237206 132510661090412162 118717850442208926)))) (.seq (.seq (.seq (.w4 285346342176886142 142076274792402730 57073391723545102 98170919182637974) (.w4 195557585703471902 192603580276343026 59183088250855342 203721558298789518)) (.seq (.w4 139685580173938742 256321147593753522 135180996891450786 223420936820424766) (.w4 4292770426454126 47780379444314130 121393533371090238 142638460337982182))) (.seq (.seq (.w4 189649548911778382 68331669217416466 132510661090936466 118717850442208926) (.w4 285346342176886142 142076274792402730 57073391723545102 70498887637910)) (.seq (.w4 279715816320598126 97180023897132610 103093201795091786 103801038171086362) (.seq (.w4 195562988668389978 189649548864332206 97464329306969442 121528622988725110) (.w4 18511315521963730 248473777433022366 136588994742258470 59322666055311514))))))) (.seq (.seq (.seq (.seq (.seq (.w4 206956295600802658 142783960950970014 208508947830086222 103129017520686066) (.w4 122934314368827553 121245348612472954 219628708453745978 190778682838553966)) (.seq (.w4 291686117671505274 189649548911779994 142359588092318994 59183607898901110) (.w4 59604149627586190 206956287010605750 189366746800393910 208508947810684206))) (.seq (.seq (.w4 142076274792400594 57073391723545102 285348008660507542 35543446520138718) (.w4 117448909830852394 118187799912324074 303365624110848505 132507968281186238)) (.seq (.w4 39726561036799950 219622051065693722 111535595815634058 106893268602260766) (.w4 236935918984038914 140668899892338154 119140161734776074 59041182526021550)))) (.seq (.seq (.seq (.w4 146021361257223930 35539924624545030 248473777433019398 54958119179882438) (.w4 1900761402776138 97181243726176014 100137714426253186 103801038171086362)) (.seq (.w4 273672294678465498 189507355532531126 118574969808557326 59183264302698446) (.w4 203721558298789518 121530444176101430 136594440528135890 248473777433019398))) (.seq (.seq (.w4 214279836736262086 120123571660720566 9077574669114158 230740252474278134) (.w4 192464320151096898 75510007093464362 206956278420408002 189366746800393910)) (.seq (.w4 35538090676129070 136594440549370330 57073391724856910 249141680403451258) (.seq (.w4 266915787142268750 77902325122799362 37368476840692886 118574969884052858) (.w4 60871049052887958 206956278420408246 189366746800393910 35538090695265582)))))) (.seq (.seq (.seq (.seq (.w4 57073391719751598 249041953190282874 44543473072282086 234402412301976062) (.w4 103233922150637646 100142963042619350 94228092995443194 203723830198732434)) (.seq (.w4 106753007898791990 132508054273329754 280809732579460818 111960934766549530) (.w4 56796284632501210 233979783377522646 142362186568635830 249143797690862894))) (.seq (.seq (.w4 100137980817114958 119138611254467066 59041182463496142 146021361257223930) (.w4 285347132504216838 261848395931618079 32722748134594230 8937116125954062)) (.seq (.w4 192464307265803622 3870453841368366 70388075528382 135179794276352062) (.w4 113367712697353526 44403959831922630 56788716998036254 118574969805804810)))) (.seq (.seq (.seq (.w4 285346342176886142 57073391626293034 56824541319732118 65796023529049665) (.w4 196540450187058666 257483008200737886 290979110341910922 195558474630635510)) (.seq (.w4 141802277423881826 119140161734776074 103233922100694990 206956278420408950) (.w4 189366746800393910 142216338050321710 58340024924178006 285346990792706854))) (.seq (.seq (.w4 115056372523566066 54959201730797722 298721866748462394 44411695052297962) (.w4 97469672268170850 56791933889219550 142216337991469530 121533180088092246)) (.seq (.w4 192605126314361842 142363552501927226 59041182505439018 96477367241870178) (.seq (.w4 132510661091198618 118717850442208926 122796639297376199 305759341448366830) (.w4 31173355831362246 279153600783259734 190210402824818562 305089482322285858))))))))
def a24 : List (Nat × Nat) := [(199,4198954020193375719807156029497363),(207,2308399384184618441913557199122051010581299219),(697,34397831187329981034831007579212349459),(839,6110751314287403161922440571271992760364695678),(792,77078282198312691211763731),(298,47356343812741448465686430271408766995),(2086,3126651621155559217278123359322478267250799277564039938174),(1009,8265042104532859093011),(740,626470505960996887910083526675),(2167,54283063874186700698973482185950548483754214068170396593339375948885500518417)]
noncomputable def s25 := ReplayFast.carry4 6 s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s24,ReplayFast.get4 s24 0) p24).1 a24 = true := by
  simp only [s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : ReplayFast.Good4 f s24) : ReplayFast.Good4 f s25 := ReplayFast.splice4 h ok24

def p25 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.seq (.w4 18511148268593069 196125615595690902 44969752909389862 5708438887400162) (.w4 9078738383733822 47218885484806162 215402460653099786 192323569780465966)) (.seq (.w4 103234059522872674 98449603338634898 141798987629793238 59322666055307214) (.w4 146021361257223930 18510602789393670 47639838546693414 1900224533561610))) (.seq (.seq (.w4 118577138764546822 38352131668476091 5700059404632322 192605122064225558) (.w4 305759341357141290 31173355831362246 28359396353841386 189649574679219554)) (.seq (.w4 66079400096404754 236089780347930730 118290801838065714 118430796292882610) (.w4 85781803529740206 132510661090936466 118717850442208926 142641771719363986)))) (.seq (.seq (.seq (.w4 128430540906237894 9360497073101367 1908475168626026 192323582662738694) (.w4 21286814854349326 243547711848908314 142500935606272638 116186839038234006)) (.seq (.w4 113226760467846722 189790385224751094 77339418249598298 59041182504520070) (.w4 102529044880362530 132510661091460770 118717850442208926 141796024029877686))) (.seq (.seq (.w4 109322106967363542 109286059278145513 104642585415977374 305048774571524974) (.w4 132507968281185858 141797372594556878 5673994553065998 259308841732210878)) (.seq (.w4 280001495882467746 59182199170473726 195563087430354574 59322666055307214) (.seq (.w4 146021361257223930 118994111303193862 30724477240674250 47499617432437634) (.w4 77761811197529822 122377750961135090 139691077756324670 60589557026064206)))))) (.seq (.seq (.seq (.seq (.w4 206118570889906630 305052137470369574 118577203188929894 101966395590381354) (.w4 204424932070196882 195563087471512302 59464533162790846 203721558298789526)) (.seq (.w4 118720779650273334 18508360583942086 104224899830717334 141938092899241918) (.w4 11303493988720754 11892938407218494 9359324296445962 137720787103580814))) (.seq (.seq (.w4 135182444323871354 189928906306552322 190771969892357410 118575038563552834) (.w4 206956278420408002 189366746800393910 23577404545666350 212061891272502)) (.seq (.w4 56655547112423682 78182859569661515 27236966877694002 120121175148004066) (.w4 75509281132190110 206956278420408002 189366746800393910 74348245165083950)))) (.seq (.seq (.seq (.w4 65660624719416650 119838038156707742 68648341453212970 135180743516818441) (.w4 208790508770363294 98730438506651230 143060969137571786 248480743851887854)) (.seq (.w4 60871323861847850 59182392434821970 141938092889671310 190774018687180894) (.w4 121393284497480818 58759698918744542 96477332881082958 132510661091198618))) (.seq (.seq (.w4 142361748485904030 53410152883785006 27234127781627198 46620657863165174) (.w4 249738696749679954 190775457408549058 215828207811723459 139685571476392350)) (.seq (.w4 2044818926010530 118575253311915254 77337554228416462 102529062060754626) (.seq (.w4 132510661091460770 118717850442208926 18508717039357306 122092864708778902) (.w4 118432737584160550 288022192684598534 256219798341880850 142646753902789610))))))) (.seq (.seq (.seq (.seq (.seq (.w4 142363552346611630 59183049558527786 58478215351961230 96477341471279698) (.w4 132510661091198618 118717850442208926 292245726176677266 32588143993070047)) (.seq (.w4 226517273123684802 189365947763195958 119879024956609814 239324711032259165) (.w4 293933888967741282 269731675053955742 200484900930522050 104499838029204730))) (.seq (.seq (.w4 119842096723467978 95076765531442754 189790312169938746 142363552346608986) (.w4 77337554155669122 102529062060754658 132510661091460770 118717850442208926)) (.seq (.w4 280706892808918706 139684682481733566 292250703963817822 126983301458497322) (.w4 22729802426288454 138565100414111562 219199572295486814 92966008215634702)))) (.seq (.seq (.seq (.w4 132510661090674314 189366746721228446 285347983069349438 192888482605602903) (.w4 189790282105160458 56226651789923674 60590128235846711 38071631877967618)) (.seq (.w4 38634079287709250 18514845951787906 95076963067823366 141795044856500098) (.w4 192605122063832422 68332219093688238 132510661090936466 118717850442208926))) (.seq (.seq (.w4 141939995578666386 280745023680480830 203865546935829365 190212597600027430) (.w4 258013223038031138 268605843988616746 27379662828406602 118574969645629502)) (.seq (.w4 68329843800215502 92818175364236994 59464533084669570 203721558298789526) (.seq (.w4 204424824817389622 118999368345650750 141934832897296330 96061239726940078) (.w4 52709915386776386 193163596525667850 775677575628334 25403900479733774)))))) (.seq (.seq (.seq (.seq (.w4 26113798492068490 190212597600027430 59183225733977378 203721558298789518) (.w4 122234131617878070 56228391251809970 123219099726222638 73819451979238831)) (.seq (.w4 120580521871083338 45247667338288497 26114099360104450 120545921744831270) (.w4 298859688043285934 1767037812148170 280704625111663594 192748909086313906))) (.seq (.seq (.w4 285351049581106462 85783667550919574 92818175364238462 58901475757065858) (.w4 59322666055304838 146021361257223930 204425537716163846 277853605356834754)) (.seq (.w4 5699926380054350 20196815280215346 47218885484806162 280566224099811094) (.seq (.w4 273524397434929662 98449053769473626 192322105199239658 96478660103965994) (.w4 204424932070459034 135181920306794434 59182938060167978 203721558298789518))))) (.seq (.seq (.seq (.w4 116780553944109110 230886221427318317 222016018629593154 61997223816005826) (.w4 58759698918737994 244674831548747118 206956278420408902 118717850442208926)) (.seq (.w4 280563909162343211 235955519818631842 116745451032878194 136590077039676714) (.w4 59041182488398674 92958895672199758 59464533084931722 203721558298789526))) (.seq (.seq (.w4 141937379987623990 285349593489803234 47781650760633591 17952574604509346) (.w4 142361937583213866 206956287010605750 189366746800393910 200445426956443566)) (.seq (.w4 119704383034297750 774500738990774 139683527028055186 189790290692871454) (.seq (.w4 61997223832260558 59746192745498258 203721558298789534 142641067429400630) (.w4 101371986136995258 210760893723383262 6119449105986 0))))))))
def a25 : List (Nat × Nat) := [(46,25921568671520865532544062508681535502),(44,20097387140221406865421552790578378392014908669964),(219,261358128019240268296134336634230977830931),(62,12052991704952500614718543898118739892411624823366120783454227),(402,22472818009845265747059978101981296371650653323283),(528,128759233702948603344208010),(317,179607591705320355710175167449684236883885453656457235),(48,5537692071705558695538287773614099),(851,212356967687741153402102304708463415156753),(1628,22016377540168759393056246370061777073558386122771),(875,152938488262285146101465306),(856,133595527281722727777689757),(609,510091749560679125759824232467),(1738,189339092571201615721591270421987924068369035510005779),(829,626459926937382198723456794643),(13,12053414731346688775468886577271522322169039309436143704088590),(1352,188587606318890772673372487871106800929032746272268307),(1424,893097159816856305522722414326373703404990356994291312742598193848523929712066604)]
noncomputable def s26 := ReplayFast.carry4 6 s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s25,ReplayFast.get4 s25 0) p25).1 a25 = true := by
  simp only [s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : ReplayFast.Good4 f s25) : ReplayFast.Good4 f s26 := ReplayFast.splice4 h ok25

def p26 : ReplayFast.Prog := (.seq (.seq (.seq (.seq (.seq (.w4 85922489566303809 1904081481438498 101966670468287786 102529062060754658) (.seq (.w4 58901475758114466 195701716111918726 96479892809129566 203723830198994586) (.w4 35680576279351350 305472425984591110 281267433286340278 141938092841963454))) (.seq (.w4 136594440574929370 259313084056050582 232857143178497382 6690857073705122) (.seq (.w4 634944372802626 279998674088951814 68333919686034674 273529547113563794) (.w4 59464533162792374 203721558298789526 35680576279351350 280564536037803270)))) (.seq (.seq (.w4 98590229368610618 215366551386132034 60595204844226382 98590735981545906) (.seq (.w4 55951666473930306 248476363155382074 59182199130361806 203721558298789518) (.w4 141937379987623990 85782207261771746 116746099667312558 69174535204675387))) (.seq (.w4 230886221464934250 222013948453914690 92538534392694978 69455842531412118) (.seq (.w4 92958912852592714 203723830198470282 120967494222680118 168923863079258082) (.w4 203019043347174106 166990284982391566 165301482365195066 163753408646419294))))) (.seq (.seq (.seq (.w4 162205343517971330 160235065923670954 158827738283316194 157138948551021574) (.seq (.w4 155309412740568130 153479894109721722 152213303957722286 150946692331017426) (.w4 149680789373916394 51444145523856622 251292315469157490 199642254132974418))) (.seq (.w4 208646421169509822 122096044120414610 237636629961315114 120972660981178150) (.seq (.w4 176001349733911982 35254794758724146 116746099802049914 85781666046218518) (.w4 192323574072937910 148271486049260898 146441834274164834 202877549964234814)))) (.seq (.seq (.w4 285348893506867282 136590905968364842 142361666922287410 93663910267917670) (.seq (.w4 59183547779713710 58478215351961230 96477341471279698 132510661091198618) (.w4 118717850442208926 141939995578666386 257762163819189939 288020358710631410))) (.seq (.seq (.w4 291822654700981462 192744317568882106 59183607941895442 59604149627586190) (.w4 58901475974123458 203721558298789510 99999764490947886 93137201317874178)) (.seq (.w4 75789454684262145 112803195223213302 251292912294632926 58054778976668486) (.w4 95778309833433190 291681942973521914 119137790982954138 101966167957114154)))))) (.seq (.seq (.seq (.seq (.w4 59183607898900406 59604149627586190 90145413137370514 141934833161408474) (.seq (.w4 121393284497480818 92818166774041170 59464533084669570 203721558298789526) (.w4 118716415963500598 106189963385671035 257762163806604235 280560747878220898))) (.seq (.w4 121390436657465290 189790385091576810 118574969808557406 288023601507539862) (.seq (.w4 285348309298645962 92966008273833946 114494282601268874 132510661090936466) (.w4 118717850442208926 298859137120702250 115905879602694818 35255829738227682)))) (.seq (.seq (.w4 99996736501915642 141942654221488090 142363552346611630 114492882482171690) (.seq (.w4 58619996485912210 58759698918737534 206956287010605750 189366746800393910) (.w4 59360371597184302 293514738742008313 142360322529238478 206956278420409170))) (.seq (.seq (.w4 189366746800393910 122831531441982766 23433485683590613 18088484576367942) (.w4 28644307542281950 31320333930928622 39760013400278374 70392366695330)) (.seq (.w4 27514451712868610 192743909668357166 192605126361158922 122232868952542522) (.w4 123501473389022590 122801621227736498 59041182486568442 61441128618461826))))) (.seq (.seq (.seq (.w4 146021361326559182 99856870916429062 59325019738542022 65656143977881518) (.seq (.w4 33288678803441610 106335412461575602 69456826094914178 99856956747351698) (.w4 59329559445184902 206958812528578346 132510124301031070 4823135661526318))) (.seq (.w4 5701326423392274 261847953279354158 211383297179894 192743909462186790) (.seq (.w4 189649570383598870 118574969808426258 56928879005601150 94228088551968670) (.w4 285347132674871230 142078838981330582 189366746800396026 118614101186776758)))) (.seq (.seq (.w4 265924916659820917 358855505675586 89724411855438434 189508910140688874) (.seq (.w4 208365560393569554 56928879005603622 94228088551968670 285347132674871230) (.w4 142078838981330582 189366746800396026 18549746966138550 65662252680810369))) (.seq (.seq (.w4 119134848745277262 121528622988724150 56931361513215778 94228088551968670) (.w4 59322726376214462 203723830276329258 118716115315789878 142078113069996950)) (.seq (.w4 65658300131680174 142364132087760810 119138576823027658 206956278420408246) (.w4 189366746800393910 142077541887184174 61475806140630738 0)))))))
def a26 : List (Nat × Nat) := [(700,1544923888451991188375779139033372552184415317433405022222),(859,180358987004108610369560453304472438918294947418718227),(661,306288361906611702447558802692195028721681),(754,10344660321640217710528493658693758),(421,7600959317879315234835),(436,495234050610426034696560574483)]
noncomputable def s27 := ReplayFast.carry4 6 s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : ReplayFast.fits4 (ReplayFast.runProg 6 (ReplayFast.evenMask 2731) (s26,ReplayFast.get4 s26 0) p26).1 a26 = true := by
  simp only [s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1]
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
  let v : Nat := (if page < 22 then (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x27e04fbc9f713ed27d84fac8500c6418c0317862c0c3418422fd85d60b70169c2a385438a8014f0298c52e8a48148828dc5148a0f123423b0469888a10681fc438f86600ca619282fd05f90b90161429e053b0a7014dc28f05110a1213a825d847808700f581e9836d06060be413802030212012400c8014 else 0x286050bca17142d285850aca1514292850509ca1314252848508ca1114212840507ca0f141d2838506ca0d14192830505ca0b14152828504ca0914112820503ca07140d2818502ca0514092810501ca0314052808500ca01140128004ffc9ff13fd27f84fec9fd13f927f04fdc9fb13f527e84fcc9f913f1) else (if page < 3 then 0x28e051bca37146d28d851aca35146928d0519ca33146528c8518ca31146128c0517ca2f145d28b8516ca2d145928b0515ca2b145528a8514ca29145128a0513ca27144d2898512ca2514492890511ca2314452888510ca211441288050fca1f143d287850eca1d1439287050dca1b1435286850cca191431 else (if page < 4 then 0x296052bca5714ad295852aca5514a92950529ca5314a52948528ca5114a12940527ca4f149d2938526ca4d14992930525ca4b14952928524ca4914912920523ca47148d2918522ca4514892910521ca4314852908520ca411481290051fca3f147d28f851eca3d147928f051dca3b147528e851cca391471 else 0x29e053bca7714ed29d853aca7514e929d0539ca7314e529c8538ca7114e129c0537ca6f14dd29b8536ca6d14d929b0535ca6b14d529a8534ca6914d129a0533ca6714cd2998532ca6514c92990531ca6314c52988530ca6114c1298052fca5f14bd297852eca5d14b9297052dca5b14b5296852cca5914b1))) else (if page < 8 then (if page < 6 then 0x2a6054bca97152d2a5854aca9515292a50549ca9315252a48548ca9115212a40547ca8f151d2a38546ca8d15192a30545ca8b15152a28544ca8915112a20543ca87150d2a18542ca8515092a10541ca8315052a08540ca8115012a0053fca7f14fd29f853eca7d14f929f053dca7b14f529e853cca7914f1 else (if page < 7 then 0x2ae055bcab7156d2ad855acab515692ad0559cab315652ac8558cab115612ac0557caaf155d2ab8556caad15592ab0555caab15552aa8554caa915512aa0553caa7154d2a98552caa515492a90551caa315452a88550caa115412a8054fca9f153d2a7854eca9d15392a7054dca9b15352a6854cca991531 else 0x2b6056bcad715ad2b5856acad515a92b50569cad315a52b48568cad115a12b40567cacf159d2b38566cacd15992b30565cacb15952b28564cac915912b20563cac7158d2b18562cac515892b10561cac315852b08560cac115812b0055fcabf157d2af855ecabd15792af055dcabb15752ae855ccab91571)) else (if page < 9 then 0x2be057bcaf715ed2bd857acaf515e92bd0579caf315e52bc8578caf115e12bc0577caef15dd2bb8576caed15d92bb0575caeb15d52ba8574cae915d12ba0573cae715cd2b98572cae515c92b90571cae315c52b88570cae115c12b8056fcadf15bd2b7856ecadd15b92b7056dcadb15b52b6856ccad915b1 else (if page < 10 then 0x2c6058bcb17162d2c5858acb1516292c50589cb1316252c48588cb1116212c40587cb0f161d2c38586cb0d16192c30585cb0b16152c28584cb0916112c20583cb07160d2c18582cb0516092c10581cb0316052c08580cb0116012c0057fcaff15fd2bf857ecafd15f92bf057dcafb15f52be857ccaf915f1 else 0x2ce259c0b37966e2cda59b0b35966a2cd259a0b3396662cca5990b3196622cc25980b2f965e2cba5970b2d965a2cb25960b2b96562caa5950b2996522ca25940b27964e2c9a5930b25964a2c925920b2396462c8a5910b2196422c825900b1f963e2c7a58f0b1d96392c7058dcb1b16352c6858ccb191631)))) else (if page < 16 then (if page < 13 then (if page < 12 then 0x2d625ac0b5796ae2d5a5ab0b5596aa2d525aa0b5396a62d4a5a90b5196a22d425a80b4f969e2d3a5a70b4d969a2d325a60b4b96962d2a5a50b4996922d225a40b47968e2d1a5a30b45968a2d125a20b4396862d0a5a10b4196822d025a00b3f967e2cfa59f0b3d967a2cf259e0b3b96762cea59d0b399672 else 0x2de25bc0b7796ee2dda5bb0b7596ea2dd25ba0b7396e62dca5b90b7196e22dc25b80b6f96de2dba5b70b6d96da2db25b60b6b96d62daa5b50b6996d22da25b40b6796ce2d9a5b30b6596ca2d925b20b6396c62d8a5b10b6196c22d825b00b5f96be2d7a5af0b5d96ba2d725ae0b5b96b62d6a5ad0b5996b2) else (if page < 14 then 0x2e625cc0b97972e2e5a5cb0b95972a2e525ca0b9397262e4a5c90b9197222e425c80b8f971e2e3a5c70b8d971a2e325c60b8b97162e2a5c50b8997122e225c40b87970e2e1a5c30b85970a2e125c20b8397062e0a5c10b8197022e025c00b7f96fe2dfa5bf0b7d96fa2df25be0b7b96f62dea5bd0b7996f2 else (if page < 15 then 0x2ee25dc0bb7976e2eda5db0bb5976a2ed25da0bb397662eca5d90bb197622ec25d80baf975e2eba5d70bad975a2eb25d60bab97562eaa5d50ba997522ea25d40ba7974e2e9a5d30ba5974a2e925d20ba397462e8a5d10ba197422e825d00b9f973e2e7a5cf0b9d973a2e725ce0b9b97362e6a5cd0b999732 else 0x2f645ec4bd817af2f5c5eb4bd617ab2f545ea4bd417a72f4c5e94bd217a32f445e84bd0179f2f3c5e74bce179b2f345e64bcc17972f2c5e54bca17932f245e44bc8178f2f1c5e34bc6178b2f145e24bc417872f0c5e14bc217832f045e04bc0177f2efc5df4bbe177b2ef45de4bbc17772eec5dd0bb99772))) else (if page < 19 then (if page < 17 then 0x2fe45fc4bf817ef2fdc5fb4bf617eb2fd45fa4bf417e72fcc5f94bf217e32fc45f84bf017df2fbc5f74bee17db2fb45f64bec17d72fac5f54bea17d32fa45f44be817cf2f9c5f34be617cb2f945f24be417c72f8c5f14be217c32f845f04be017bf2f7c5ef4bde17bb2f745ee4bdc17b72f6c5ed4bda17b3 else (if page < 18 then 0x306a60d0c199832306260c0c17982e305a60acc1518293050609cc1318253048608cc1118213040607cc0f181c30366068c0c9818302c6054c0a181330246044c08180f301c6034c06180b30146024c041807300c6014c02180330046004c0017ff2ffc5ff4bfe17fb2ff45fe4bfc17f72fec5fd4bfa17f3 else 0x30ea61d0c39987230e261c0c37986e30da61b0c35986a30d261a0c33986630ca6190c31986230c26180c2f985e30ba6170c2d985a30b26160c2b985630aa6150c29985230a26140c27984e309a6130c25984a30926120c239846308a6110c21984230826100c1f983e307a60f0c1d983a307260e0c1b9836)) else (if page < 20 then 0x316a62d0c5998b2316262c0c5798ae315a62b0c5598aa315262a0c5398a6314a6290c5198a231426280c4f989e313a6270c4d989a31326260c4b9896312a6250c49989231226240c47988e311a6230c45988a31126220c439886310a6210c41988231026200c3f987e30fa61f0c3d987a30f261e0c3b9876 else (if page < 21 then 0x31ea63d0c7998f231e263c0c7798ee31da63b0c7598ea31d263a0c7398e631ca6390c7198e231c26380c6f98de31ba6370c6d98da31b26360c6b98d631aa6350c6998d231a26340c6798ce319a6330c6598ca31926320c6398c6318a6310c6198c231826300c5f98be317a62f0c5d98ba317262e0c5b98b6 else 0x326a64d0c999932326264c0c97992e325a64b0c95992a325264a0c939926324a6490c91992232426480c8f991e323a6470c8d991a32326460c8b9916322a6450c89991232226440c87990e321a6430c85990a32126420c839906320a6410c81990232026400c7f98fe31fa63f0c7d98fa31f263e0c7b98f6))))) else (if page < 33 then (if page < 27 then (if page < 24 then (if page < 23 then 0x32ea65d0cb9997232e265c0cb7996e32da65b0cb5996a32d265a0cb3996632ca6590cb1996232c26580caf995e32ba6570cad995a32b26560cab995632aa6550ca9995232a26540ca7994e329a6530ca5994a32926520ca39946328a6510ca1994232826500c9f993e327a64f0c9d993a327264e0c9b9936 else 0x336a66d0cd999b2336266c0cd799ae335a66b0cd599aa335266a0cd399a6334a6690cd199a233426680ccf999e333a6670ccd999a33326660ccb9996332a6650cc9999233226640cc7998e331a6630cc5998a33126620cc39986330a6610cc1998233026600cbf997e32fa65f0cbd997a32f265e0cbb9976) else (if page < 25 then 0x33ec67d4cfa19f333e467c4cf819ef33dc67b4cf619eb33d467a4cf419e733cc6794cf219e333c46784cf019df33bc6774cee19db33b46764cec19d733ac6754cea19d333a46744ce799ce339a6730ce599ca33926720ce399c6338a6710ce199c233826700cdf99be337a66f0cdd99ba337266e0cdb99b6 else (if page < 26 then 0x346e68d8d1a9a34346668c8d189a30345e68b8d169a2c345668a8d149a28344e6898d129a2434466888d109a20343e6878d0e9a1c34366868d0c9a18342e6858d0a9a1434266848d089a10341e6838d069a0c34166828d049a08340e6818d029a0434066804d0019ff33fc67f4cfe19fb33f467e4cfc19f7 else 0x34ee69d8d3a9a7434e669c8d389a7034de69b8d369a6c34d669a8d349a6834ce6998d329a6434c66988d309a6034be6978d2e9a5c34b66968d2c9a5834ae6958d2a9a5434a66948d289a50349e6938d269a4c34966928d249a48348e6918d229a4434866908d209a40347e68f8d1e9a3c347668e8d1c9a38))) else (if page < 30 then (if page < 28 then 0x356e6ad8d5a9ab435666ac8d589ab0355e6ab8d569aac35566aa8d549aa8354e6a98d529aa435466a88d509aa0353e6a78d4e9a9c35366a68d4c9a98352e6a58d4a9a9435266a48d489a90351e6a38d469a8c35166a28d449a88350e6a18d429a8435066a08d409a8034fe69f8d3e9a7c34f669e8d3c9a78 else (if page < 29 then 0x35f06bdcd7b1af535e86bccd791af135e06bbcd771aed35d86bacd751ae935d06b9cd731ae535c86b8cd711ae135c06b7cd6f1add35b86b6cd6d1ad935b06b5cd6b1ad535a86b4cd691ad135a06b3cd671acd35986b2cd651ac935906b1cd631ac535886b0cd611ac135806af8d5e9abc35766ae8d5c9ab8 else 0x36706cdcd9b1b3536686cccd991b3136606cbcd971b2d36586cacd951b2936506c9cd931b2536486c8cd911b2136406c7cd8f1b1d36386c6cd8d1b1936306c5cd8b1b1536286c4cd891b1136206c3cd871b0d36186c2cd851b0936106c1cd831b0536086c0cd811b0136006bfcd7f1afd35f86becd7d1af9)) else (if page < 31 then 0x36f46de4dbc1b7736ec6dd4dba1b7336e46dc4db81b6f36dc6db4db61b6b36d46da4db41b6736cc6d94db21b6336c46d84daf9b5e36ba6d70dad9b5a36b26d60dab9b5636aa6d50da99b5236a26d40da79b4e369a6d30da59b4a36926d20da39b4536886d0cda11b4136806cfcd9f1b3d36786cecd9d1b39 else (if page < 32 then 0x37766ee8ddc9bb8376e6ed8dda9bb437666ec8dd89bb0375e6eb8dd69bac37566ea8dd49ba8374e6e98dd29ba437466e88dd09ba0373e6e78dce9b9c37366e68dcc9b98372e6e58dca9b9437266e48dc89b90371e6e38dc69b8c37166e28dc49b88370e6e18dc29b8437066e08dc09b8036fe6df4dbe1b7b else 0x37f66fe8dfc9bf837ee6fd8dfa9bf437e66fc8df89bf037de6fb8df69bec37d66fa8df49be837ce6f98df29be437c66f88df09be037be6f78dee9bdc37b66f68dec9bd837ae6f58dea9bd437a66f48de89bd0379e6f38de69bcc37966f28de49bc8378e6f18de29bc437866f08de09bc0377e6ef8dde9bbc)))) else (if page < 38 then (if page < 35 then (if page < 34 then 0x387c70f4e1e1c3b387470e4e1c1c37386c70d4e1a1c33386470c4e181c2f385c70b4e161c2b385470a4e141c27384c7094e121c2338447084e101c1f383a7070e0d9c1a38327060e0b9c16382a7050e099c1238227040e079c0e381a7030e059c0a38127020e039c06380a7010e011c0138006ffcdff1bfc else 0x391c7234e461c8a39127220e439c8439067208e409c8038fe71f8e3e9c7c38f671e0e3a9c7438e671c4e379c6d38d271a0e339c6538c8718ce309c6038be7178e2e1c5b38b47164e2c1c5738ac7154e2a1c5338a47144e281c4f389c7134e261c4b38947124e241c47388c7114e221c4338847104e201c3f) else (if page < 36 then 0x39b0735ce6b1cd539a8734ce691cd139a0733ce671ccd3998732ce651cc9398e7318e629cc439867308e609cc0397e72f8e5e1cbb397272e0e5b9cb6396a72d0e591cb0395e72b8e561cab395472a4e541ca7394c7290e519ca239427280e4f9c9e393a7270e4d9c9a3932725ce4b1c9439267248e481c8f else (if page < 37 then 0x3a387468e8c9d183a2e7458e8a9d143a267448e889d103a1e7434e861d0b3a147424e841d073a0c7414e821d033a047404e801cff39fc73f0e7d9cfa39f273e0e7b9cf639ea73d0e799cf239e073bce771ced39d873ace751ce939d0739ce731ce539c8738ce711ce139c0737ce6f1cdd39b8736ce6d1cd9 else 0x3ac47584eb01d5e3aba7570ead9d5a3ab27560eab9d563aaa7550ea99d523aa27540ea79d4e3a9a7530ea59d4a3a927520ea39d463a8a750cea11d413a8074f8e9e9d3c3a7674e8e9c9d383a6e74d8e9a9d333a6474c4e981d2f3a5c74b4e961d2b3a5474a4e941d263a4a7490e911d213a40747ce8f1d1d))) else (if page < 41 then (if page < 39 then 0x3b6476bced71dad3b5876aced51da93b50769ced31da53b48768ced11da13b40767cece9d9c3b347664ecb9d943b267648ec89d903b1e7638ec69d8b3b147624ec39d853b08760cec11d803afe75f8ebe9d7c3af675e8ebc9d783aee75d8eba9d733ae475c4eb81d6f3adc75aceb51d683ace7594eb21d63 else (if page < 40 then 0x3d7a999d04a266c4a6494fd1e09dfa3bf077dcefa9df33be477c4ef69dec3bd677a8ef49de83bcc7790ef19de23bc27780eef9ddd3bb8776ceed1dd93bb0775ceeb1dd43ba27740ee79dce3b9a7730ee59dca3b927720ee29dc43b867708ee09dc03b7c76f4ede1dbb3b7476e4edc1db73b6c76d4eda1db3 else 0x4a8e7eb507226833dc49349064a6493d629920f3f9fec4c849235240a5a048e4924d2b224583cf08418f3a9f76437896e4f39255e415c8ee9241266a40809535368259d48949458fcc24744c949b6922ba1ff48927b68f6b9e674a5082990a8a47340b4836529f26b94c16953d31f1f9a495091ad24c26d2)) else (if page < 42 then 0x495e8245217a1174ba29584fc921154208935d27a20d23ebc9a5107fa10243ba9ac91d7a5ad48ac94e51fe26894450837106f9e7c3e6889a528fa15544ce89b112320174490931512ca2584c129951333265b420a84e912da3dd49ce9899300a5d042ca7f29325a4d3488e80551f31ee741d89ab4f841ed5 else (if page < 43 then 0x3cda94a90dc21cb497886ccf481f9d40e07fc8f4f1f3b3d187a390a222514d0c7e290bc21a742327cbcf939f4c40889759331a61a42f890a91dfa5ed497e8fe8f4d9e6c4a667ce8f4925314d588639256a0aa4cfe918131025374ade80ed01b9e9c3f7482cd285a44c43469a692f32545489092752e621eb else 0x8051002a15241ea86ed08e23a8))))))
  (v >>> (15*(i%64))) &&& 32767
noncomputable def wantedMask (i : Nat) : Nat := outDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet) i)
noncomputable def outRhs (i : Nat) : Nat :=
  let r := outRef i
  if r<5054 then rootDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup) r)
  else if r<7776 then prevDec ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet) (r-5054)) else get4 s27 (r-7776)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg0 : ∀ i : Fin 64, wantedMask (0+i.val)=outRhs (0+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg1 : ∀ i : Fin 64, wantedMask (64+i.val)=outRhs (64+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg2 : ∀ i : Fin 64, wantedMask (128+i.val)=outRhs (128+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg3 : ∀ i : Fin 64, wantedMask (192+i.val)=outRhs (192+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg4 : ∀ i : Fin 64, wantedMask (256+i.val)=outRhs (256+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg5 : ∀ i : Fin 64, wantedMask (320+i.val)=outRhs (320+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg6 : ∀ i : Fin 64, wantedMask (384+i.val)=outRhs (384+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg7 : ∀ i : Fin 64, wantedMask (448+i.val)=outRhs (448+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg8 : ∀ i : Fin 64, wantedMask (512+i.val)=outRhs (512+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg9 : ∀ i : Fin 64, wantedMask (576+i.val)=outRhs (576+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg10 : ∀ i : Fin 64, wantedMask (640+i.val)=outRhs (640+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg11 : ∀ i : Fin 64, wantedMask (704+i.val)=outRhs (704+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg12 : ∀ i : Fin 64, wantedMask (768+i.val)=outRhs (768+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg13 : ∀ i : Fin 64, wantedMask (832+i.val)=outRhs (832+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg14 : ∀ i : Fin 64, wantedMask (896+i.val)=outRhs (896+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg15 : ∀ i : Fin 64, wantedMask (960+i.val)=outRhs (960+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg16 : ∀ i : Fin 64, wantedMask (1024+i.val)=outRhs (1024+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg17 : ∀ i : Fin 64, wantedMask (1088+i.val)=outRhs (1088+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg18 : ∀ i : Fin 64, wantedMask (1152+i.val)=outRhs (1152+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg19 : ∀ i : Fin 64, wantedMask (1216+i.val)=outRhs (1216+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg20 : ∀ i : Fin 64, wantedMask (1280+i.val)=outRhs (1280+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg21 : ∀ i : Fin 64, wantedMask (1344+i.val)=outRhs (1344+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg22 : ∀ i : Fin 64, wantedMask (1408+i.val)=outRhs (1408+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg23 : ∀ i : Fin 64, wantedMask (1472+i.val)=outRhs (1472+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg24 : ∀ i : Fin 64, wantedMask (1536+i.val)=outRhs (1536+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg25 : ∀ i : Fin 64, wantedMask (1600+i.val)=outRhs (1600+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg26 : ∀ i : Fin 64, wantedMask (1664+i.val)=outRhs (1664+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg27 : ∀ i : Fin 64, wantedMask (1728+i.val)=outRhs (1728+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg28 : ∀ i : Fin 64, wantedMask (1792+i.val)=outRhs (1792+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg29 : ∀ i : Fin 64, wantedMask (1856+i.val)=outRhs (1856+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg30 : ∀ i : Fin 64, wantedMask (1920+i.val)=outRhs (1920+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg31 : ∀ i : Fin 64, wantedMask (1984+i.val)=outRhs (1984+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg32 : ∀ i : Fin 64, wantedMask (2048+i.val)=outRhs (2048+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg33 : ∀ i : Fin 64, wantedMask (2112+i.val)=outRhs (2112+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg34 : ∀ i : Fin 64, wantedMask (2176+i.val)=outRhs (2176+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg35 : ∀ i : Fin 64, wantedMask (2240+i.val)=outRhs (2240+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg36 : ∀ i : Fin 64, wantedMask (2304+i.val)=outRhs (2304+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg37 : ∀ i : Fin 64, wantedMask (2368+i.val)=outRhs (2368+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg38 : ∀ i : Fin 64, wantedMask (2432+i.val)=outRhs (2432+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg39 : ∀ i : Fin 64, wantedMask (2496+i.val)=outRhs (2496+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg40 : ∀ i : Fin 64, wantedMask (2560+i.val)=outRhs (2560+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg41 : ∀ i : Fin 64, wantedMask (2624+i.val)=outRhs (2624+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg42 : ∀ i : Fin 64, wantedMask (2688+i.val)=outRhs (2688+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outPg43 : ∀ i : Fin 7, wantedMask (2752+i.val)=outRhs (2752+i.val) := by
  unfold wantedMask outRhs
  simp only [s27, s26, s25, s24, s23, s22, s21, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, seedValue, rhs]
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2.p40331RootLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1.bankLookup).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.packet).1, (Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.bankLookup).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem outEq (i : Nat) (hi : i<2759) : wantedMask i=outRhs i := by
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
    · by_cases he33_38 : i<2432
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
      · by_cases he38_41 : i<2624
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

end CollectiveLeaf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1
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
